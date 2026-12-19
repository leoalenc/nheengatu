# Kadiwéu NP determiner agreement

This working bundle adds the first number/gender-sensitive classifier paradigm for `TheSG` and `ThePL`, and includes a treebank-derived NP fixture for building out the broader determiner test set.

## Current scope

`KBC_NONDEITIC` stores `class : KbcClassifier`, where `KbcClassifier` is a number-by-gender surface paradigm. The current `kbcJoClassifier` has overt `ijo` (masculine singular), `ajo` (feminine singular), and `ijoa` (plural, for either gender). It also has a zero realization in every number/gender cell, so `TheSG` and `ThePL` can be silent as in Nheengatu. This lets bare Kadiwéu forms such as `niwatece` and `liGeladi` parse through the existing abstract syntax. Portuguese supplies its article for these same analyses (for example, `liGeladi` → `a casa dele/dela`). No classifier meanings such as Sitting or Absent are added to the abstract syntax.

The regression set checks overt and silent determiner forms, including bare bound and possessed nouns, plural gender neutralization, and Kadiwéu-to-Portuguese translation. The Portuguese translations are retained in the TSV fixture for the broader test set.

## Treebank fixture

`testfiles/kbc-np-determiners.tsv` contains 96 NP records from the 199-sentence `kbc_unicamp-ud-test(4).conllu` snapshot, covering 86 sentences. Selection is by a `DET` token whose dependency relation is `det`; each record includes the nominal head, a surface subtree approximation, full sentence context, and all Portuguese translation fields carried by the previously created translation table. Multiple determiner dependents on one nominal head are grouped into one record.

The `NP_core_DET_plus_head` column isolates the agreement pair. `NP_surface_approx` adds the nominal head's dependency descendants while stopping at clause/coordination boundaries; consult the full sentence column when constituency is not recoverable from the UD tree.

## Run

From this directory, with GF 3.12 available on `PATH`, run:

```sh
testfiles/test-kbc-np-determiners.sh
```

The test compiles the Kadiwéu, Portuguese, and Nheengatu concretes. It checks overt and silent classifier realizations, parses bare bound and possessed NPs, and verifies Portuguese translations of `liGeladi` and `niwatece`.
