# GrammKYP test guide

Each suite has one canonical UTF-8 text file, one sentence per line. Use Git for revision history. Only the four files below supply inputs to the active clause tests. The default category is Comment.

| File | Rows | Parsed | Rejected with known vocabulary | Unknown vocabulary |
|---|---:|---:|---:|---:|
| GraPor-Pos.txt | 224 | 224 | 0 | 0 |
| GraPor-Neg.txt | 12 | 0 | 12 | 0 |
| GraYrl-Pos.txt | 130 | 130 | 0 | 0 |
| GraYrl-Neg.txt | 163 | 2 | 161 | 0 |

## Running

Use Python 3.8+ and GF 3.12 on PATH, or set GF to its absolute path. From the repository root run

```sh
python3 testfiles/run.py --regressions --coverage
python3 testfiles/provenance.py
```

For quick source tests use `python3 testfiles/run.py`. The first command additionally runs six Kadiwéu suites in kbc/ and measures Kadiwéu generation. The older possessive shell entry point delegates to metaparadigms. The determiner fixture now explicitly tests ClassifierSG/PL GoingAway and silent TheSG/PL. No grammar changes were needed.

The runner checks the ID index, duplicates, GF vocabulary, source analyses and grammatical controls. A mismatch with the expected outcome returns nonzero. See [the negative test guide](negatives-32.md) for the attachment tests, retired forms and spelling probes. The review labels describe proposed contrasts, not confirmed causes of rejection. A control may differ by multiple edits. A grammatical control must parse. Issue #15 restored por-p041, 044, 087 and 090. All Portuguese positives must now parse. The runner checks the intended tree in those cases and four controls. It also tests postnominal deles/delas and two distinct modifiers in *o retrato dele do teu irmão*. The current Picture entry lacks *quadro*. GF distinguishes the referents but leaves their semantic roles open. See #31 for the interpretation of the Nheengatu stimuli. The new Portuguese negatives test standard written agreement. No Portuguese negative file was located in the available branches or release tag. This is a starter suite.

Results are local in ignored results/. Check run-status.txt first. A source-only run does not refresh coverage files. inputs.json records every parse per stable ID. Use a tree as key in trees.json to retrieve its variants and recovery status. back.json lists reanalyses by surface. matrix.tsv reports overlapping function counts. revision.json records input digests, GF and Git metadata. Generated GFS files expect the grammar directory as working directory. Keep private reports out of Git.

## Editing

Use cases.tsv to attach identifiers, source provenance, controls and proposed violations. Its line field points into the current file. Source ordinals refer to d004624 before migration. IDs stay stable when rows move. Update line numbers and hashes when editing and allocate fresh IDs for new examples. A hash covers the exact UTF-8 sentence without the line ending. For example, run `printf %s 'aé surí' | sha256sum`. Keep historical mapping.tsv and negative-review.tsv as migration evidence.

## Migration and review

Inventory hashes and counts in inventory.tsv describe the original checkout. The final 133-row Nheengatu source at dce744b and its 142-row predecessor at 8c99279 have identical sets of 131 trimmed sentences. Rows 5 and 119 of the former duplicate 4 and 118. The earlier 142 GF commands map through revisions.tsv to all 131 current IDs. Rules are specific to this inventory. The historical replacement of niti by ti requires linguistic interpretation and is not a general spelling rule. The file at treebank/GraYrl-Pos.txt is v1.0.0 evidence. Its 243 rows yield 138 mappings covering all 131 IDs and 105 historical-only rows. Mapping uses text after explicit token substitutions. No correspondence between the Portuguese and Nheengatu rows is inferred from position.

The 171 historical Nheengatu negatives include four aliases (76, 77, 140 and 171) and four retired lexical cases (16, 17, 139 and 144). Of 163 active cases, 161 must fail with known vocabulary and two must preserve both attachment families. No unknown tokens are expected. The two additional Maria ximbiú probes are reported separately in results/negative-diagnostics.json. Retired IDs remain reserved in negative-review.tsv. Recover original texts from attic/GraYrl-Neg.gfs by command ordinal.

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

### First Kadiwéu property predicate with person agreement (#25)

The regression in `kbc/test-kbc-heavy.py` uses UD_Kadiweu-Unicamp
at [4ef4ff0](https://github.com/UniversalDependencies/UD_Kadiweu-Unicamp/blob/4ef4ff093da979cc9274cf37dbd041c486489815/kbc_unicamp-ud-test.conllu).
The GF spelling uses G for ǥ. Compare the following examples without
sentence punctuation.

| Evidence | Kadiwéu | Interpretation |
| --- | --- | --- |
| ped-gramm-4 | niwatece iwaGadi | A canoa está pesada. |
| van-data-39 | idiwa wetiadi iwaGadi | Third-person plural subject |
| van-data-58, hil-data-52 | ee idiwaaGadi, ee idiwaGadi | First-person singular subject |
| ped-gramm-1 | ajo liwatece ja iwaGadi | Possessed subject with perfective ja |

GF prefers the long vowel (see StandardForm for iwaaGadi) and also
accepts the short spelling. Stage and individual readings share a
predicate in this fragment (compare hil-data-36 and hil-data-38).
The two source strings *a canoa está pesada* and *igara i pusé uikú*
share a tree that generates *niwatece iwaaGadi* and *niwatece iwaGadi*.
For ped-gramm-1 we test only the aspect-neutral projection
*ajo liwatece iwaGadi*. The abstract Pred cannot express perfective ja.

The first-person pronoun now has the form *ee*. To prevent spurious
translations, qualities supplied as a single third-person form retain
an agreement placeholder for first and second person. Heavy still lacks
second person, first-person plural, attributive use and intensification.
The runner sends Heavy and pronominal subjects directly to GF because
a standalone state cannot select the appropriate person.

Compared with 34721da, complete trees increase from 1,876 to 1,930
of 15,833. All 54 additions contain Heavy. Of 354 positive inputs,
86 have at least one complete tree (previously 60) and 37 have all
trees complete (previously 25). The default reverse check recovers 454
trees and leaves 1,476 pending. Completeness measures absence of gaps
in the output. It does not establish that every classifier choice or
translation is appropriate in context.

### Property agreement audit (#25)

Sources are the UD snapshot above and the TBP lexicon snapshot
`2a2ce1f03e0ae58e70307135949cba343af0a57654e4f216cdebac6612d8f1ca`.
The table separates attested clause forms from lexical candidates.
It covers all 15 quality constants in GraKbc.

| Quality | Evidence and decision |
| --- | --- |
| Heavy | Third person is invariant across number in the sample. See above. |
| Happy | Use ninitibeci (hil-data-2) and ninitibigiwaji (hil-data-32, van-data-29). Compare the negative forms in ped-gramm-51 and hil-data-48 before choosing a positive 1SG. The lexicon's idinitibece row differs from the corpus in several cells. |
| Red | Use the six forms listed under idixagodi ‘estar vermelho’, reading the slots as 1,2,3 SG then 1,2,3 PL. Only 3SG ixagodi is corroborated here (hil-data-62, van-data-69). Verify the slot interpretation with the lexicon editors. |
| Hot | dapicoGo occurs with singular and plural biju subjects (hil-data-61,63). The dapicogo row has divergent spellings and transitivity. |
| Beautiful | Compare iwaalo libiniena (hil-data-1), iwaalepodi libinienigipi (hil-data-15), libinienigi (ped-gramm-20) and libinienaGa (ped-gramm-43). Investigate nominal agreement and the controller of gender and number. Existing invariant output is provisional. |
| Dirty | napioi is nominal in ped-gramm-45,46. Check how the verbal idapioi row relates to that analysis before importing it. |
| Delicious | Compare lidi and lideGegi (ped-gramm-12,15) and the negative alidi (ped-gramm-11). Investigate nominal predication. |
| Hard | The dakake row includes both hardness and cost. Verify its person forms for physical hardness. |
| Expensive, Cheap | Compare dakake lojetedi and adakake loojedi. Inspect the price noun as agreement controller (ped-gramm-49 and the etogoli examples). |
| Good, New, Alive | Lexical candidates ele, gela, ewikegi need independent clause tests. GraPor currently maps both Alive and Hard to duro. Check vivo separately. |
| Strong | Check whether idoniciwadi ‘estar firme, estar forte’ covers the intended contexts. |
| Round | No secure paradigm identified in this pass. |

The shared operation kbcPredicate wraps mkIrrVerb and keeps the
attributive form independent. It selects explicit forms. Deriving
plurals automatically from a singular would give incompatible predictions
for Heavy, Happy and Red. The 1SG idi- versus 3SG i- correspondence in
Heavy and Red is worth testing on held-out verbs before generalization.
Existing attributive entries have not been validated by this audit.

The regression uses constructed clauses for the Red 1SG and 3PL
and the Happy plural with an overt noun. It tests GF generation and
parsing, including rejection of the intended plural tree with a singular
predicate. These checks do not constitute independent corpus attestations.
