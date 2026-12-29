# GrammKYP tests

Run `python3 testfiles/run.py --regressions --coverage` from the repository root. See [the test guide](testfiles/README.md) for the four canonical source files, known exceptions and reproducibility notes.

## Kadiwéu NP determiner agreement

The current grammar uses silent `TheSG` and `ThePL`. Overt classifiers have their own abstract constructors. For example, `ijo weiigi` uses `ClassifierSG GoingAway` with Lake. The regression tests both bare forms and overt classifiers, including gender agreement and plural neutralization.

## Treebank fixture

`testfiles/kbc/kbc-np-determiners.tsv` contains 96 NP records from the 199-sentence `kbc_unicamp-ud-test(4).conllu` snapshot, covering 86 sentences. Selection is by a `DET` token whose dependency relation is `det`; each record includes the nominal head, a surface subtree approximation, full sentence context, and all Portuguese translation fields carried by the previously created translation table. Multiple determiner dependents on one nominal head are grouped into one record.

The `NP_core_DET_plus_head` column isolates the agreement pair. `NP_surface_approx` adds the nominal head's dependency descendants while stopping at clause/coordination boundaries; consult the full sentence column when constituency is not recoverable from the UD tree.

## Run

From this directory, with GF 3.12 available on `PATH`, run:

```sh
testfiles/kbc/test-kbc-np-determiners.sh
```

The test compiles the Kadiwéu, Portuguese, and Nheengatu concretes. It checks overt and silent classifier realizations, parses bare bound and possessed NPs, and verifies Portuguese translations of `liGeladi` and `niwatece`.
