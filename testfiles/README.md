# GrammKYP test guide

Each suite has one canonical UTF-8 text file, one sentence per line. Use Git for revision history. Only the four files below supply inputs to the active clause tests. The default category is Comment.

| File | Rows | Parsed | Rejected with known vocabulary | Unknown vocabulary |
|---|---:|---:|---:|---:|
| GraPor-Pos.txt | 224 | 224 | 0 | 0 |
| GraPor-Neg.txt | 12 | 0 | 12 | 0 |
| GraYrl-Pos.txt | 130 | 130 | 0 | 0 |
| GraYrl-Neg.txt | 167 | 2 | 161 | 4 |

## Running

Use Python 3.8+ and GF 3.12 on PATH, or set GF to its absolute path. From the repository root run

```sh
python3 testfiles/run.py --regressions --coverage
python3 testfiles/provenance.py
```

For quick source tests use `python3 testfiles/run.py`. The first command additionally runs six Kadiwéu suites in kbc/ and measures Kadiwéu generation. The older possessive shell entry point delegates to metaparadigms. The determiner fixture now explicitly tests ClassifierSG/PL GoingAway and silent TheSG/PL. No grammar changes were needed.

The runner checks the ID index, duplicates, GF vocabulary, source analyses and grammatical controls. New unexpected failures return nonzero. Known exceptions are reported and allowed. The review labels describe proposed contrasts, not confirmed causes of rejection. A control may differ by multiple edits. A grammatical control must parse. Issue #15 restored por-p041, 044, 087 and 090. All Portuguese positives must now parse. The runner checks the intended tree in those cases and four controls. It also tests postnominal deles/delas and two distinct modifiers in *o retrato dele do teu irmão*. The current Picture entry lacks *quadro*. GF distinguishes the referents but leaves their semantic roles open. See #31 for the interpretation of the Nheengatu stimuli. The new Portuguese negatives test standard written agreement. No Portuguese negative file was located in the available branches or release tag. This is a starter suite.

Results are local in ignored results/. Check run-status.txt first. A source-only run does not refresh coverage files. inputs.json records every parse per stable ID. Use a tree as key in trees.json to retrieve its variants and recovery status. back.json lists reanalyses by surface. matrix.tsv reports overlapping function counts. revision.json records input digests, GF and Git metadata. Generated GFS files expect the grammar directory as working directory. Keep private reports out of Git.

## Editing

Use cases.tsv to attach identifiers, source provenance, controls and proposed violations. Its line field points into the current file. Source ordinals refer to d004624 before migration. IDs stay stable when rows move. Update line numbers and hashes when editing and allocate fresh IDs for new examples. A hash covers the exact UTF-8 sentence without the line ending. For example, run `printf %s 'aé surí' | sha256sum`. Keep historical mapping.tsv and negative-review.tsv as migration evidence.

## Migration and review

Inventory hashes and counts in inventory.tsv describe the original checkout. The final 133-row Nheengatu source at dce744b and its 142-row predecessor at 8c99279 have identical sets of 131 trimmed sentences. Rows 5 and 119 of the former duplicate 4 and 118. The earlier 142 GF commands map through revisions.tsv to all 131 current IDs. Rules are specific to this inventory. The historical replacement of niti by ti requires linguistic interpretation and is not a general spelling rule. The file at treebank/GraYrl-Pos.txt is v1.0.0 evidence. Its 243 rows yield 138 mappings covering all 131 IDs and 105 historical-only rows. Mapping uses text after explicit token substitutions. No correspondence between the Portuguese and Nheengatu rows is inferred from position.

Of 171 historical negative inputs, four become duplicates (76, 77, 140 and 171). All 167 distinct forms are retained. In negative-review.tsv, yrl-n006 and yrl-n007 each receive 4,704 trees. The parser can treat kunhã as the subject and the following possessed phrase as a possessor inside the locative complement. Review these readings before tightening the grammar. The old spelling taua hid the second case. Entries 16, 17 and 144 contain simbiú and 139 contains s. These four lexical gaps are excluded from the known-vocabulary rejection count. Rejection alone does not prove ungrammaticality.

## Plural possessors and issue #31

See [Cruz and the brother examples](cruz-31.md) for the working interpretation and the new contrasts. The 138 original mappings include two now marked retired-31. Their historical IDs remain in mapping.tsv. The TBP join leaves the active yrl_id empty (a dash) for these two rows. It does not substitute the new example for an earlier stimulus.

## Coverage after #31

| Source | Rows with a complete tree | All analyses complete | Complete distinct trees |
|---|---:|---:|---:|
| Portuguese | 41/224 | 15 | 1,197/13,277 |
| Nheengatu | 19/130 | 10 | 1,834/12,441 |
| Combined | 60/354 | 25 | 1,876/15,833 |

The source sets share 9,885 trees. Compared with #15, the new plural tests add 112 distinct trees to the union, including 98 with a complete realization. The change reflects the test inventory. The GF sources are unchanged. Generation gives 4,220 blank trees and 9,737 with incomplete output only. Complete means a nonempty variant without unresolved markers. All retained source rows kept their tree sets. This measures formal coverage only.

At the recorded grammar fingerprint the runner caches GF constituent realizations and recomposes Pred, locatives and Poss according to the current concrete. Direct GF agreed on 150 sampled trees during the initial audit. A change to any GF source or the --direct flag selects direct whole-tree generation, which can be very slow. The default back-parse checks forms generated without mkPsorNP. It confirmed 400 trees and left 1,476 pending. Use --full-back for exhaustive reparsing. A timeout aborts the score and records the affected commands. Increase --timeout as needed.

## Private TBP comparison

Use the comparison reports from leoalenc/kadiweu issue 170 produced with compare_grammyep_kadiweu.py. To validate their 243 stimulus strings and join document source, record index and UID to historical and canonical IDs, run

```sh
python3 testfiles/provenance.py --reports ~/kadiweu/data/reports/grammyep-kadiweu-comparison
```

The local tbp-links.tsv retains the match type and role of the Portuguese field. Multiple links and missing links are expected. A matching backtranslation does not establish elicitation provenance. Review candidates in the original adjudication tables before scoring translation adequacy.
