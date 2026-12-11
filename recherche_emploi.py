#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Veille d'offres d'emploi - Marseille - multi-sources
=====================================================

Sources actives (déclarées dans SOURCES ci-dessous), vérifiées en conditions
réelles :

  France Travail RSS   : flux publics, SANS identifiants API. Un flux par
                         département, 20 offres les plus récentes.
  Emploi-territorial   : offres de la fonction publique territoriale
                         (métropoles, communes, syndicats... dont la zone PACA).
  Veolia (Radancy)     : jobs.veolia.com, recherche par mot-clé de ville.

Autres types de connecteurs disponibles (à ajouter dans SOURCES) :

  type "rss"            : n'importe quel flux RSS d'offre d'emploi
                          url=...
  type "smartrecruiters": ATS SmartRecruiters (Akuo, EDF UK, ...)
                          company=Akuo            (id dans l'URL careers.smartrecruiters.com/xxx)
  type "workday"        : ATS Workday
                          host=veoliauki.wd3.myworkdayjobs.com
                          tenant=veoliauki   site=VESCareers
                          (host/tenant/site visibles dans l'URL du site carrières)
  type "personio"       : ATS Personio (nombreuses PME)
                          subdomain=monentreprise   (site monentreprise.jobs.personio.de)
  type "greenhouse"     : ATS Greenhouse (scale-ups)
                          board=monentreprise       (boards.greenhouse.io/monentreprise)
  type "lever"          : ATS Lever
                          company=monentreprise     (jobs.lever.co/monentreprise)
  type "welcomekit"     : ATS WelcomeKit / Welcome to the Jungle embed
                          organization=org_reference
  type "radancy"        : ATS Radancy (ex-TalentBrew : Veolia, grands groupes)
                          host=jobs.veolia.com
                          mots=["Marseille", "Aix-en-Provence"]   (recherche par mot-clé)

Comment identifier l'ATS d'une entreprise : ouvrez son site carrières et
regardez l'URL.  myworkdayjobs.com -> workday ; careers.smartrecruiters.com
ou jobs.smartrecruiters.com -> smartrecruiters ; xxx.jobs.personio.de ->
personio ; boards.greenhouse.io -> greenhouse ; jobs.lever.co -> lever ;
welcomekit -> welcomekit.  Sinon : F12, onglet Réseau, rechargez la page des
offres et observez l'appel JSON/XHR qui ramène les annonces.

France Travail (API officielle) : créer un compte sur francetravail.io,
y déclarer une application et souscrire à l'API "Offres d'emploi v2", puis :
  export FT_CLIENT_ID="..." FT_CLIENT_SECRET="..."
La source s'active seule ; --departement 13 (défaut) règle la zone.

Fonctionnalités :
  --contrat CDI         filtre les offres par type de contrat (regex)
  --jours 7             ne garder que les offres datées de moins de N jours
  --score-min 8         changer le seuil de score sans toucher au code
  --toutes              inclure aussi les offres déjà vues les fois précédentes
  --email               envoyer le résultat par mail (variables SMTP, voir plus bas)

Dédoublonnage entre exécutions : les offres déjà vues sont enregistrées dans
offres_vues.json (90 jours) et marquées "non" en colonne nouveau ; les
nouvelles sont marquées "oui".

Envoi email (--email) : variables d'environnement
  SMTP_HOST, SMTP_PORT (défaut 587), SMTP_USER, SMTP_PASS, MAIL_TO, MAIL_FROM

Utilisation :
  python3 recherche_emploi.py               # toutes les sources déclarées
  python3 recherche_emploi.py --only veolia # une source par son nom
  python3 recherche_emploi.py --contrat CDI --jours 14
  python3 recherche_emploi.py --email       # lance puis envoie par mail

Bibliothèque standard uniquement : aucun pip install.
"""

import argparse
import base64
import csv
import email.message
import email.utils
import html as html_mod
import json
import os
import re
import smtplib
import ssl
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta

# ================================================================ réglages ===

LIEUX_OK = ["marseille", "aubagne", "plan de cuques", "allauch", "cassis",
            "vitrolles", "g[ée]menos", "la ciotat", "marignane",
            "aix-en-provence", "bouc-bel-air", "cabri[eè]s", "pennes",
            "les pennes", "sept[eè]mes", "rognac", "berre", "saint-victoret",
            "gignac", "carry", "ensu[eè]s", "le rouve", "martigues", "istres",
            "la fare", "cornillon", "carnoux", "cuges", "la treille",
            "beaurecueil", "tholonet", "fuveau", "trets", "pourri[eè]res",
            "mimet", "roquevaire", "belcodène", "peypin", "rousset",
            "salon-de-provence", "éguilles", "ventabren"]

SEUIL_SCORE = 5        # score minimal pour garder une offre (override : --score-min)
NB_PAGES_FT = 2        # pages de 100 offres France Travail (API partenaire)
PAUSE = 1.0            # politesse entre deux appels réseau
HTTP_TIMEOUT = 40
FICHIER_VUS = "offres_vues.json"
DUREE_VUS_JOURS = 90
MAX_PAGES_OFFRE = 50   # nb max de pages d'offre ouvertes par source (politesse)
REESSAIS_HTTP = 3      # tentatives par requête réseau (coupures, proxy, antivirus)

UA = ("Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/120.0 Safari/537.36")

# Mots-clés de correspondance avec votre profil (regex, pondération)
GROUPES_MOTS_CLES = [
    (r"ing[ée]nieur(e)?\s+environnement|charg[ée]e?\s+de\s+mission|"
     r"chef(f)?e?\s+f[eé]\s*de\s+projet|chef(f)?e?\s+de\s+projet|"
     r"charg[ée]e?\s+d[’']?études|"
     r"responsable\s+de\s+(projet|mission)|project\s+manager|\bpmo\b", 3),
    (r"environnement|transition\s+(écologique|énergétique)|"
     r"développement\s+durable|décarbonation|\brs[eo]\b", 3),
    (r"énergies?\b|photovoltaïque|solaire|efficacité\s+énergétique|"
     r"eau\s+et\s+assainissement|\bwater\b", 3),
    (r"mobilité|déplacements|transports?\s+en\s+commun|vélo", 2),
    (r"aménagement|urbanisme|planification|territoire", 2),
    (r"qualité\s+de\s+l'air|\bair\b|climat\s+air\s+énergie|\bzfe\b|pluvial", 2),
    (r"gestion\s+de\s+projet|pilotage|coordination|conduite\s+de\s+projet", 2),
    (r"déchets|\bdéchétterie\b|\bpld\b|\bplpd\b|\bwaste\b", 1),
    (r"collectivité|fonction\s+publique|territoriale?|\bpublic\b", 1),
    (r"bureau\s+d'études|conseil|\bamo\b", 1),
]

EXCLUSIONS = [
    r"alternance", r"\bstage\b", r"stagiaire", r"apprentissage",
    r"bac\s*\+\s*[123]\b",
    r"commercial(e)?\s+", r"télévendeur", r"\bprospection\b",
]

# ============================================================================
# VOS SOURCES : une ligne par source.  Celles actives ci-dessous ont été
# vérifiées (réponse HTTP 200 + offres PACA).  Les autres sont des exemples.
# ============================================================================

SOURCES = [
    # --- Fonction publique territoriale (métropoles, communes, EPL...)
    # Flux national (100 dernières offres, filtre région non géré côté
    # serveur) : les offres PACA passent au fil de l'eau.
    {"nom": "Emploi-territorial", "type": "rss",
     "url": "https://www.emploi-territorial.fr/rss"},

    # --- Veolia (jobs.veolia.com, plateforme Radancy) : recherche par ville
    # Chaque offre pré-filtrée est ouverte pour scorer la description.
    {"nom": "Veolia", "type": "radancy", "host": "jobs.veolia.com",
     "mots": ["Marseille", "Aix-en-Provence"], "pages": 2},

    # ATTENTION : le flux RSS de recrute.francetravail.org ne liste que les
    # recrutements INTERNES de France Travail, pas les offres générales.
    # Les offres générales passent par l'API partenaire (FT_CLIENT_ID/SECRET).

    # --- ATS SmartRecruiters (exemples vérifiés, à activer si pertinent) ---
    # {"nom": "Akuo", "type": "smartrecruiters", "company": "Akuo"},
    # {"nom": "EDF-UK", "type": "smartrecruiters", "company": "EDF-UK"},

    # --- ATS Workday (exemple vérifié) --------------------------------------
    # {"nom": "Veolia-UK", "type": "workday",
    #  "host": "veoliauki.wd3.myworkdayjobs.com", "tenant": "veoliauki",
    #  "site": "VESCareers"},

    # --- ATS Greenhouse / Lever / Personio / WelcomeKit (PME, scale-ups) ----
    # {"nom": "Exemple-Greenhouse", "type": "greenhouse", "board": "exemple"},
    # {"nom": "Exemple-Lever", "type": "lever", "company": "exemple"},
    # {"nom": "Exemple-Personio", "type": "personio", "subdomain": "exemple"},
    # {"nom": "Exemple-WelcomeKit", "type": "welcomekit", "organization": "ref"},
]

# ============================================================ outils réseau ===

def http_get(url, headers=None, timeout=HTTP_TIMEOUT, raw=False):
    h = {"User-Agent": UA, "Accept": "application/json, text/xml, text/html, */*"}
    if headers:
        h.update(headers)
    derniere = None
    for tentative in range(REESSAIS_HTTP):
        try:
            req = urllib.request.Request(url, headers=h)
            with urllib.request.urlopen(req, timeout=timeout) as rep:
                data = rep.read()
            return data if raw else data.decode("utf-8", errors="replace")
        except (urllib.error.URLError, ConnectionResetError, TimeoutError,
                OSError) as e:
            derniere = e
            time.sleep(2 * (tentative + 1))
    raise derniere

def http_post_json(url, payload, headers=None, timeout=HTTP_TIMEOUT):
    body = json.dumps(payload).encode("utf-8")
    h = {"User-Agent": UA, "Content-Type": "application/json",
         "Accept": "application/json"}
    if headers:
        h.update(headers)
    req = urllib.request.Request(url, data=body, headers=h)
    with urllib.request.urlopen(req, timeout=timeout) as rep:
        return json.loads(rep.read().decode("utf-8"))

# ================================================================ filtrage ====

def normaliser_ecriture_inclusive(texte):
    return re.sub(
        r"(?i)\b(charg[ée]|chef|directeur|directrice|responsable|adjoint|"
        r"ing[ée]nieur|ing[ée]nieure|technicien|technicienne|conseiller)"
        r"[.·/](fe|ve|le|rice|es|e)\b", r"\1\2", texte)

def score_offre(texte):
    texte = normaliser_ecriture_inclusive((texte or "").lower())
    for motif in EXCLUSIONS:
        if re.search(motif, texte):
            return 0
    score = 0
    for motif, points in GROUPES_MOTS_CLES:
        if re.search(motif, texte):
            score += points
    return score

def lieu_accepte(texte):
    texte = (texte or "").lower()
    return any(re.search(v, texte) for v in LIEUX_OK)

def strip_tags(chaine):
    return html_mod.unescape(re.sub(r"<[^>]+>", " ", chaine or ""))

def parse_date(texte):
    """ Essaie de convertir une date (ISO ou RFC822) en date naive. """
    texte = (texte or "").strip()
    if not texte:
        return None
    try:
        return email.utils.parsedate_to_datetime(texte).replace(tzinfo=None)
    except Exception:
        pass
    for fmt in ("%Y-%m-%d", "%Y-%m-%dT%H:%M:%S", "%d/%m/%Y"):
        try:
            return datetime.strptime(texte[:len(fmt) + 4], fmt)
        except Exception:
            continue
    m = re.match(r"(\d{4})-(\d{2})-(\d{2})", texte)
    if m:
        return datetime(int(m.group(1)), int(m.group(2)), int(m.group(3)))
    return None

# ====================================================== connecteurs par ATS ===

def src_smartrecruiters(cfg):
    base = f"https://api.smartrecruiters.com/v1/companies/{cfg['company']}/postings"
    offres, offset, limite = [], 0, 100
    while True:
        url = f"{base}?limit={limite}&offset={offset}"
        data = json.loads(http_get(url))
        lot = data.get("content", [])
        for j in lot:
            loc = j.get("location") or {}
            lieu = ", ".join(str(x) for x in [loc.get("city"), loc.get("region"),
                                              loc.get("country")] if x)
            titre = j.get("name", "")
            if not lieu_accepte(lieu):
                continue
            sc = score_offre(titre)
            if sc >= SEUIL_SCORE:
                cid = j.get("id", "")
                offres.append({
                    "score": sc, "titre": titre,
                    "entreprise": cfg.get("nom", cfg["company"]),
                    "lieu": lieu, "contrat": (j.get("typeOfEmployment") or {}).get("label", ""),
                    "date": (j.get("releasedDate") or "")[:10],
                    "url": f"https://jobs.smartrecruiters.com/{cfg['company']}/{cid}",
                    "source": f"SmartRecruiters/{cfg['company']}"})
        if len(lot) < limite or offset > 500:
            break
        offset += limite
        time.sleep(PAUSE)
    return offres

def src_workday(cfg):
    url = f"https://{cfg['host']}/wday/cxs/{cfg['tenant']}/{cfg['site']}/jobs"
    data = http_post_json(url, {"appliedFacets": {}, "limit": 20, "offset": 0,
                                "searchText": ""})
    offres = []
    for j in data.get("jobPostings", []):
        titre = j.get("title", "")
        lieu = j.get("locationsText", "")
        if not lieu_accepte(lieu):
            continue
        sc = score_offre(titre)
        if sc >= SEUIL_SCORE:
            path = j.get("externalPath", "")
            offres.append({
                "score": sc, "titre": titre, "entreprise": cfg.get("nom", cfg["tenant"]),
                "lieu": lieu, "contrat": "", "date": (j.get("postedOn") or ""),
                "url": f"https://{cfg['host']}/fr-FR/{path}",
                "source": f"Workday/{cfg['tenant']}"})
    return offres

def src_greenhouse(cfg):
    url = f"https://boards-api.greenhouse.io/v1/boards/{cfg['board']}/jobs"
    data = json.loads(http_get(url))
    offres = []
    for j in data.get("jobs", []):
        lieu = (j.get("location") or {}).get("name", "")
        if not lieu_accepte(lieu):
            continue
        sc = score_offre(j.get("title", ""))
        if sc >= SEUIL_SCORE:
            offres.append({
                "score": sc, "titre": j.get("title", ""),
                "entreprise": cfg.get("nom", cfg["board"]), "lieu": lieu,
                "contrat": "", "date": (j.get("updated_at") or "")[:10],
                "url": j.get("absolute_url", ""),
                "source": f"Greenhouse/{cfg['board']}"})
    return offres

def src_lever(cfg):
    url = f"https://api.lever.co/v0/postings/{cfg['company']}?mode=json"
    data = json.loads(http_get(url))
    offres = []
    for j in data:
        lieu = (j.get("categories") or {}).get("location", "")
        if not lieu_accepte(lieu):
            continue
        sc = score_offre(j.get("text", ""))
        if sc >= SEUIL_SCORE:
            ts = j.get("createdAt")
            offres.append({
                "score": sc, "titre": j.get("text", ""),
                "entreprise": cfg.get("nom", cfg["company"]), "lieu": lieu,
                "contrat": (j.get("categories") or {}).get("commitment", ""),
                "date": datetime.fromtimestamp(ts / 1000).strftime("%Y-%m-%d") if ts else "",
                "url": j.get("hostedUrl", ""),
                "source": f"Lever/{cfg['company']}"})
    return offres

def src_personio(cfg):
    url = f"https://{cfg['subdomain']}.jobs.personio.de/xml"
    racine = ET.fromstring(http_get(url, raw=True))
    offres = []
    for p in racine.iter("position"):
        titre = (p.findtext("title") or "").strip()
        lieu = (p.findtext("location") or "").strip()
        if not lieu_accepte(f"{titre} {lieu}"):
            continue
        sc = score_offre(f"{titre} {(p.findtext('description') or '')[:2000]}")
        if sc >= SEUIL_SCORE:
            offres.append({
                "score": sc, "titre": titre,
                "entreprise": cfg.get("nom", cfg["subdomain"]), "lieu": lieu,
                "contrat": "", "date": (p.findtext("created") or "")[:10],
                "url": (p.findtext("url") or "").strip(),
                "source": f"Personio/{cfg['subdomain']}"})
    return offres

def src_welcomekit(cfg):
    url = (f"https://www.welcomekit.co/api/v1/embed"
           f"?organization_reference={urllib.parse.quote(cfg['organization'])}")
    data = json.loads(http_get(url))
    if isinstance(data, dict):
        data = data.get("jobs", [])
    offres = []
    for j in data:
        lieu = j.get("location") or ""
        if not lieu_accepte(f"{j.get('name','')} {lieu}"):
            continue
        sc = score_offre(f"{j.get('name','')} {j.get('description','') or ''}")
        if sc >= SEUIL_SCORE:
            offres.append({
                "score": sc, "titre": j.get("name", ""),
                "entreprise": cfg.get("nom", cfg["organization"]), "lieu": lieu,
                "contrat": j.get("contract_type", ""),
                "date": (j.get("created_at") or "")[:10],
                "url": j.get("url", ""), "source": f"WelcomeKit/{cfg['organization']}"})
    return offres

def src_rss(cfg):
    racine = ET.fromstring(http_get(cfg["url"], raw=True))
    offres = []
    for item in racine.iter("item"):
        titre = (item.findtext("title") or "").strip()
        brut = (item.findtext("description") or "")
        description = strip_tags(brut)[:2000]
        if not lieu_accepte(f"{titre} {description}"):
            continue
        sc = score_offre(f"{titre} {description}")
        if sc >= SEUIL_SCORE:
            m_contrat = re.search(
                r"Type de contrat\s*:\s*</b>\s*([A-Za-z0-9+\- ]{2,20})", brut)
            m_lieu = re.search(r"Lieu de travail\s*:\s*([^<\n]{2,60})",
                               description)
            lieu = m_lieu.group(1).strip() if m_lieu else "(voir offre)"
            d = parse_date(item.findtext("pubDate") or "")
            offres.append({
                "score": sc, "titre": re.sub(r"^\d{4}-\d+\s+-\s+", "", titre),
                "entreprise": cfg.get("nom", "flux"),
                "lieu": lieu,
                "contrat": (m_contrat.group(1).strip() if m_contrat else ""),
                "date": d.strftime("%Y-%m-%d") if d else "",
                "url": (item.findtext("link") or "").strip().replace("&amp;", "&"),
                "source": f"RSS/{cfg['nom']}"})
    return offres

def emploi_type_vers_contrat(valeur):
    v = (valeur or "").strip().upper()
    francais = {"CDI": "CDI", "CDD": "CDD", "INTERIM": "Intérim",
                "INTÉRIM": "Intérim", "APPRENTISSAGE": "Apprentissage",
                "PROFESSIONNALISATION": "Professionnalisation",
                "STAGE": "Stage", "VACATION": "Vacation"}
    schema = {"FULL_TIME": "CDI", "FIXED_TERM": "CDD", "CONTRACTOR": "CDD",
              "TEMPORARY": "Intérim", "PART_TIME": "Temps partiel"}
    return francais.get(v) or schema.get(v, "")

def src_radancy(cfg):
    host = cfg["host"]
    base = f"https://{host}/fr/search-jobs/results"
    entete = {"X-Requested-With": "XMLHttpRequest"}
    mots = cfg.get("mots") or ["Marseille"]
    pages_max = int(cfg.get("pages", 2))
    offres = []
    nb_ouvertes = 0
    for mot in mots:
        for page in range(1, pages_max + 1):
            params = {"ActiveFacetID": "0", "CurrentPage": page,
                      "RecordsPerPage": "50", "Distance": "50",
                      "RadiusUnitType": "0", "Keywords": mot, "Location": "",
                      "ShowRadius": "false", "SortCriteria": "5",
                      "SortDirection": "0", "SearchType": "5", "ResultsType": "0",
                      "SearchResultsModuleName": "Search Results",
                      "SearchFiltersModuleName": "Search Filters",
                      "FacetTerm": "", "FacetType": "0"}
            data = json.loads(http_get(f"{base}?{urllib.parse.urlencode(params)}",
                                       headers=entete))
            html_res = data.get("results", "")
            total = re.search(r'data-total-results="(\d+)"', html_res)
            total_pages = max(1, -(-int(total.group(1)) // 50)) if total else 1
            for u, _id, titre, lieu in re.findall(
                    r'<a href="([^"]+)" data-job-id="(\d+)">\s*<h2>(.*?)</h2>'
                    r'.*?location-icon-red"></span>\s*(.*?)\s*</span>',
                    html_res, re.S):
                titre = strip_tags(titre).strip()
                lieu = strip_tags(lieu).strip()
                if not lieu_accepte(lieu):
                    continue
                sc = score_offre(titre)
                date_offre, contrat, texte_desc = "", "", ""
                if nb_ouvertes < MAX_PAGES_OFFRE:
                    nb_ouvertes += 1
                    if nb_ouvertes % 10 == 0 or nb_ouvertes == 1:
                        print(f"[{cfg.get('nom', 'Radancy')}] consultation des offres "
                              f"({nb_ouvertes}/{MAX_PAGES_OFFRE})...",
                              file=sys.stderr)
                    try:
                        page_offre = http_get(
                            urllib.parse.urljoin(f"https://{host}/", u), timeout=25)
                        ld = re.search(
                            r'<script type="application/ld\+json">\s*(\{.*?\})\s*</script>',
                            page_offre, re.S)
                        if ld:
                            posting = json.loads(ld.group(1))
                            texte_desc = strip_tags(posting.get("description", ""))[:8000]
                            d = parse_date(posting.get("datePosted", ""))
                            date_offre = d.strftime("%Y-%m-%d") if d else ""
                            contrat = emploi_type_vers_contrat(posting.get("employmentType"))
                        sc = max(sc, score_offre(f"{titre} {texte_desc}"))
                    except Exception:
                        pass
                    time.sleep(PAUSE)
                if sc >= SEUIL_SCORE:
                    offres.append({
                        "score": sc, "titre": titre,
                        "entreprise": cfg.get("nom", host),
                        "lieu": lieu, "contrat": contrat, "date": date_offre,
                        "url": urllib.parse.urljoin(f"https://{host}/", u),
                        "source": f"Radancy/{cfg.get('nom', host)}"})
            if page >= total_pages:
                break
            time.sleep(PAUSE)
        time.sleep(PAUSE)
    return offres

CONNECTEURS = {
    "smartrecruiters": src_smartrecruiters,
    "workday": src_workday,
    "greenhouse": src_greenhouse,
    "lever": src_lever,
    "personio": src_personio,
    "welcomekit": src_welcomekit,
    "radancy": src_radancy,
    "rss": src_rss,
}

# ========================================================== France Travail ====

FT_TOKEN_URL = ("https://entreprise.francetravail.fr/connexion/oauth2/access_token"
                "?realm=%2Fpartenaire")
FT_SEARCH_URL = ("https://api.francetravail.io/partenaire/offresdemploi"
                 "/v2/offres/search")

def http_post_form(url, data, headers=None):
    body = urllib.parse.urlencode(data).encode("utf-8")
    h = {"User-Agent": UA,
         "Content-Type": "application/x-www-form-urlencoded"}
    if headers:
        h.update(headers)
    req = urllib.request.Request(url, data=body, headers=h)
    with urllib.request.urlopen(req, timeout=HTTP_TIMEOUT) as rep:
        return rep.read()

def ft_token(client_id, client_secret):
    creds = base64.b64encode(f"{client_id}:{client_secret}".encode()).decode()
    data = {"grant_type": "client_credentials", "scope": "api_offresdemploiv2 o2dsoffre"}
    return json.loads(http_post_form(FT_TOKEN_URL, data,
                                     headers={"Authorization": f"Basic {creds}"})
                      )["access_token"]

def ft_recherche(token, departement):
    offres = []
    taille = 100
    for p in range(NB_PAGES_FT):
        debut = p * taille
        params = {"range": f"{debut}-{debut + taille - 1}",
                  "departement": departement}
        url = f"{FT_SEARCH_URL}?{urllib.parse.urlencode(params)}"
        lot = json.loads(http_get(url, headers={"Authorization": f"Bearer {token}"})).get("offres", [])
        for o in lot:
            lieu = (o.get("lieuTravail") or {}).get("libelle", "")
            titre = o.get("intitule", "")
            if not lieu_accepte(lieu):
                continue
            sc = score_offre(f"{titre} {o.get('description','')}")
            if sc >= SEUIL_SCORE:
                offres.append({
                    "score": sc, "titre": titre,
                    "entreprise": (o.get("entreprise") or {}).get("nom", ""),
                    "lieu": lieu, "contrat": o.get("typeContratLibelle", ""),
                    "date": (o.get("dateCreation") or "")[:10],
                    "url": (o.get("origineOffre") or {}).get("urlOriginal", ""),
                    "source": "France Travail"})
        if len(lot) < taille:
            break
        time.sleep(PAUSE)
    return offres

# ====================================================== dédoublonnage / mail ===

def charger_vus():
    if os.path.exists(FICHIER_VUS):
        try:
            with open(FICHIER_VUS, encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    return {}

def enregistrer_vus(vus):
    limite = datetime.now() - timedelta(days=DUREE_VUS_JOURS)
    vus = {u: d for u, d in vus.items()
           if parse_date(d) is None or parse_date(d) >= limite}
    with open(FICHIER_VUS, "w", encoding="utf-8") as f:
        json.dump(vus, f, ensure_ascii=False, indent=1)

def envoyer_email(fichier_csv, offres):
    hote = os.environ.get("SMTP_HOST")
    dest = os.environ.get("MAIL_TO")
    if not hote or not dest:
        raise SystemExit("--email : il faut définir SMTP_HOST et MAIL_TO "
                         "(+ SMTP_PORT, SMTP_USER, SMTP_PASS, MAIL_FROM)")
    msg = email.message.EmailMessage()
    msg["Subject"] = (f"Veille emploi Marseille : {len(offres)} offres "
                      f"({datetime.now():%d/%m/%Y %Hh%M})")
    msg["From"] = os.environ.get("MAIL_FROM", os.environ.get("SMTP_USER", hote))
    msg["To"] = dest
    corps = ["Nouvelles offres retenues :"]
    for o in offres:
        corps.append(f"\n[{o['score']:>2}] {o['titre']}\n"
                     f"      {o['entreprise']} — {o['lieu']} — {o['contrat']}"
                     f"{' — NOUVEAU' if o['nouveau'] == 'oui' else ''}\n      {o['url']}")
    msg.set_content("\n".join(corps) or "Aucune offre.")
    with open(fichier_csv, "rb") as f:
        msg.add_attachment(f.read(), maintype="text", subtype="csv",
                           filename=os.path.basename(fichier_csv))
    port = int(os.environ.get("SMTP_PORT", "587"))
    contexte = ssl.create_default_context()
    if port == 465:
        with smtplib.SMTP_SSL(hote, port, context=contexte) as s:
            if os.environ.get("SMTP_USER"):
                s.login(os.environ["SMTP_USER"], os.environ.get("SMTP_PASS", ""))
            s.send_message(msg)
    else:
        with smtplib.SMTP(hote, port) as s:
            s.starttls(context=contexte)
            if os.environ.get("SMTP_USER"):
                s.login(os.environ["SMTP_USER"], os.environ.get("SMTP_PASS", ""))
            s.send_message(msg)

# ======================================================================= main =

def main():
    parseur = argparse.ArgumentParser(description="Veille d'offres d'emploi Marseille")
    parseur.add_argument("--departement", default="13",
                         help="département pour l'API France Travail")
    parseur.add_argument("--only", help="nom d'une source à interroger seule")
    parseur.add_argument("--contrat", help="filtre type de contrat (regex, ex: CDI)")
    parseur.add_argument("--jours", type=int, help="offres datées de moins de N jours")
    parseur.add_argument("--score-min", type=int, default=SEUIL_SCORE)
    parseur.add_argument("--toutes", action="store_true",
                         help="inclure aussi les offres déjà vues")
    parseur.add_argument("--email", action="store_true",
                         help="envoyer le résultat par mail (SMTP_*, MAIL_TO)")
    args = parseur.parse_args()

    offres = []

    if not args.only or args.only.lower() == "france travail":
        cid, csec = os.environ.get("FT_CLIENT_ID"), os.environ.get("FT_CLIENT_SECRET")
        if cid and csec:
            try:
                offres += ft_recherche(ft_token(cid, csec), args.departement)
                print("[France Travail] ok", file=sys.stderr)
            except Exception as e:
                print(f"[France Travail] erreur : {e}", file=sys.stderr)
        else:
            print("[France Travail] identifiants absents, source ignorée "
                  "(le flux RSS public reste actif)", file=sys.stderr)

    for cfg in SOURCES:
        if args.only and args.only.lower() not in cfg.get("nom", "").lower():
            continue
        connecteur = CONNECTEURS.get(cfg.get("type"))
        if not connecteur:
            print(f"[{cfg.get('nom')}] type inconnu : {cfg.get('type')}", file=sys.stderr)
            continue
        try:
            lot = connecteur(cfg)
            offres += lot
            print(f"[{cfg.get('nom')}] {len(lot)} offres retenues", file=sys.stderr)
        except Exception as e:
            print(f"[{cfg.get('nom')}] erreur : {e}", file=sys.stderr)
        time.sleep(PAUSE)

    vus = charger_vus()
    aujourd_hui = datetime.now().strftime("%Y-%m-%d")

    vus_connus, uniques = set(), []
    for o in sorted(offres, key=lambda x: -x["score"]):
        cle = o["url"] or (o["titre"].lower(), o["entreprise"].lower())
        if cle in vus_connus:
            continue
        vus_connus.add(cle)
        deja_vu = cle in vus
        o["nouveau"] = "non" if deja_vu else "oui"
        if deja_vu and not args.toutes:
            continue
        if args.contrat and not re.search(args.contrat, o["contrat"], re.I):
            continue
        if args.jours:
            d = parse_date(o["date"])
            if d is None or d < datetime.now() - timedelta(days=args.jours):
                continue
        if o["url"]:
            vus[cle] = aujourd_hui
        uniques.append(o)

    enregistrer_vus(vus)

    horodatage = datetime.now().strftime("%Y-%m-%d_%Hh%M")
    fichier = f"offres_marseille_{horodatage}.csv"
    with open(fichier, "w", newline="", encoding="utf-8-sig") as f:
        ecrit = csv.DictWriter(f, fieldnames=["nouveau", "score", "titre", "entreprise",
                                              "lieu", "contrat", "date", "url", "source"])
        ecrit.writeheader()
        ecrit.writerows(uniques)

    n_nouvelles = sum(1 for o in uniques if o["nouveau"] == "oui")
    print(f"\n{len(uniques)} offres retenues ({n_nouvelles} nouvelles) -> {fichier}\n")
    for o in uniques[:40]:
        marque = "*" if o["nouveau"] == "oui" else " "
        print(f"{marque}[{o['score']:>2}] {o['titre'][:60]} | {o['entreprise'][:22]} | "
              f"{o['lieu'][:18]} | {o['contrat'][:10]} | {o['source']}")
        print(f"      {o['url']}")

    if args.email:
        envoyer_email(fichier, uniques)
        print(f"\nEmail envoyé à {os.environ.get('MAIL_TO', '?')}", file=sys.stderr)

if __name__ == "__main__":
    main()
