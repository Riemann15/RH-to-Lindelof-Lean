# Exact local source snapshot

The exporter copied the actual source files and Lake manifest from the user's local project, recorded SHA-256 hashes of all 14 upstream modules, and checked that the corresponding compiled objects exist. It did not recompile the sources or prove that the objects match the current bytes. See the supplied user-reported audit and run verify_release.py for an independent clean rebuild. This is the conditional RH-to-Lindelof implication only.
