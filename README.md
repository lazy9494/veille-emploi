# Veille d'offres d'emploi — Marseille

Veille multi-sources (France Travail, emploi-territorial, Veolia/Radancy, ATS SmartRecruiters / Workday / Personio / Greenhouse / Lever / WelcomeKit) filtrée sur la zone de Marseille et scorée selon votre profil environnement / énergie / eau / aménagement.

Bibliothèque standard Python uniquement (aucun `pip install`).

```bash
python3 recherche_emploi.py                # toutes les sources
python3 recherche_emploi.py --only veolia  # une seule source
python3 recherche_emploi.py --contrat CDI --jours 14
python3 recherche_emploi.py --email        # + envoi SMTP (SMTP_HOST, MAIL_TO...)
```

Voir l'en-tête de `recherche_emploi.py` pour la doc complète (ajout de sources, API France Travail, dédoublonnage).
