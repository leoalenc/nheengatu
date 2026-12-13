# Kadiwéu NP determiner agreement

This working bundle adds the first number/gender-sensitive classifier paradigm for `TheSG` and `ThePL`, and includes a treebank-derived NP fixture for building out the broader determiner test set.

## Current scope

`KBC_NONDEITIC` stores `class : KbcClassifier`, where `KbcClassifier` is a number-by-gender surface paradigm. The current `kbcJoClassifier` realizes `ijo` (masculine singular), `ajo` (feminine singular), and `ijoa` for either gender in the plural. `TheSG` and `ThePL` select that paradigm. No classifier meanings such as Sitting or Absent are added to the abstract syntax.

The regression set checks attested NP forms and the plural form with a feminine noun to exercise gender neutralization. The Portuguese translations are retained in the TSV fixture for the later cross-language tests.

## Treebank fixture

`testfiles/kbc-np-determiners.tsv` contains 96 NP records from the 199-sentence `kbc_unicamp-ud-test(4).conllu` snapshot, covering 86 sentences. Selection is by a `DET` token whose dependency relation is `det`; each record includes the nominal head, a surface subtree approximation, full sentence context, and all Portuguese translation fields carried by the previously created translation table. Multiple determiner dependents on one nominal head are grouped into one record.

The `NP_core_DET_plus_head` column isolates the agreement pair. `NP_surface_approx` adds the nominal head's dependency descendants while stopping at clause/coordination boundaries; consult the full sentence column when constituency is not recoverable from the UD tree.

## Run

From this directory, with GF 3.12 available on `PATH`, run:

```sh
testfiles/test-kbc-np-determiners.sh
```

The test compiles `GraKbc.gf` and checks generation and parsing for singular masculine/feminine forms and the single plural form.
