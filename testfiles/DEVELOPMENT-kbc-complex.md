# Complex possessive NPs in Kadiwéu
## Findings for GF and UD development · v7

**Start with the head of the NP.** Several inputs have a complete parse in which GF reverses the roles assigned in UD. The most informative regression question is whether the intended reading survives, even when another reading comes first.

The [README](README-kbc-complex.md) explains how to run the tests. This note interprets the [reference results](kbc-complex-results.tsv) against the [UD links](kbc-complex-sources.tsv) and proposes follow-up work. The observations refer to the supplied December 2026 grammar and treebank snapshot. Proposed analyses require linguistic review.

## 1. Three different measures of progress

| Question | Evidence | Interpretation |
|---|---|---|
| Did the selected assertions hold? | 26 positive and 10 negative cases passed | The 12 required Portuguese translations are a subset of the positives. |
| Did GF find any analysis for the corpus input? | 12/41 links before normalization and 18/41 after it | An increase of 14.6 percentage points with the grammar held fixed. |
| What remains unscored? | 24 distinct inputs, including 2 with parses and 22 without | Each requires a decision about lexical coverage, structure or the expected reading. |

The 41 links correspond to 38 distinct normalized phrases. The 60 test rows also include constructed controls and an implicit-possessor example. The 36 passing assertions measure regression stability. They cannot establish parsing accuracy on unseen NPs.

## 2. When the first parse reverses possession

In *ped-gramm-23*, *ica nioladi lodawa*, UD identifies token 2 as the head and token 3 as its possessor. The Portuguese sentence describes the language of someone's husband or wife. Compare two analyses in the report.

**A reading compatible with the UD attachment**

```gf
Poss (mkPsor_ SG (Poss_ Her Husband))
     (ClassifierSG Absent (mkKind Language))
```

**A competing reading**

```gf
Poss (mkPsor_ SG (Poss_ Her Language))
     (ClassifierSG Absent (mkKind Husband))
```

In these trees the first argument of the outer `Poss` denotes the possessor. The second contains the head. The inner `Poss_` encodes a further implicit possessor. The choice of *Her* in the test supplies one witness. It does not establish the sex of that implicit possessor.

| Sentence | Trees | Head supported by UD | Other heads returned |
|---|---:|---|---|
| *ped-gramm-22* | 16 | Language | Brother_Of_Man, Brother_Of_Woman |
| *ped-gramm-23* | 12 | Language | Husband |
| *hil-data-33* | 12 | Knife | Husband |

**GF follow-up.** Keep both orders available. Compare the competing trees against the full sentence and record whether lexical semantics, agreement or discourse resolves the ambiguity. A general ban on postnominal possessors would lose *liGeladi João* in *ped-gramm-46*.

**UD follow-up.** Verify the direction of each `nmod:poss` against the translation and surrounding clause. Preserve a legitimate alternative GF reading unless independent evidence excludes it. The report's `other_heads` field compares final `mkKind` constants. It misses differences in possessor identity that leave the head unchanged.

## 3. Which spelling changes matter?

| Sentence IDs | Normalized phrase | What to inspect |
|---|---|---|
| *van-data-40*, *ped-gramm-55*, *hil-data-41* | *niGidoa waaca lotiidi* | Three links converge on one proximal input. |
| *van-data-41* | *idoa waaca lotiidi* | The unmarked series gives a second control for *waaca*. |
| *hil-data-33* | *niGida lodaajo lodawa* | Recognition of *lodaajo* exposes the attachment ambiguity above. |
| *van-data-31* | *ica liwigo nigaanigawaanigi* | The normalized possessor selects `Little_Boy`. Compare the constructed `Boy` control with *nigaanigi*. |

In *van-data-31* the recorded possessor lemma is *nigaanigi*. Check whether the treebank deliberately lemmatizes the diminutive under its base. A separate GF constant can coexist with that policy. Document the mapping before changing either resource.

For *van-data-40*, compare the original input, a determiner-only correction and the fully normalized phrase in the GF shell.

```text
p -cat=Item -lang=GraKbc "niGidowa waca lotiidi"
p -cat=Item -lang=GraKbc "niGidoa waca lotiidi"
p -cat=Item -lang=GraKbc "niGidoa waaca lotiidi"
```

The suite records the first and third conditions. The middle command isolates the remaining lexical question. The intended tree has a singular Cow possessor and a plural Milk head. Portuguese mass-noun realization needs its own translation test once the intended rendering is settled.

## 4. First decisions for the next iteration

### Kinship readings

*van-data-19* (*niGijoa lionigipi iwaalo*) yields four trees. *hil-data-13* (*niGijoa lionaGa iwaalo*) yields two. Both have *iwaalo* as possessor and Portuguese *filhos* in the sentence translation. Review the lexical distinctions encoded by the kinship constants with a speaker or dictionary. A useful intermediate assertion would require a Woman possessor, proximal plural GoingAway and a reviewed set of possible heads. The present runner accepts a single required tree per positive row. A set-valued assertion would require a runner change.

### Nested NPs and extraction boundaries

- In *ped-gramm-17*, GF stops at *ijo* in *ica loiigi ijo niganigi*. Test the two smaller constituents separately. Check the spelling of *niganigi* independently before attributing the failure to the inner determiner.
- In *van-data-30*, GF stops at *ajo* in *niGijo lodaajo ajo lodawa*. Compare the two constituent parses with the combined NP to investigate whether the current possessor category can take its own classifier.
- In *ped-gramm-26*, the subtree includes *ane napioi*. The shorter *João liGeladi* already passes in *ped-gramm-45*. Keep both cases so that relative-clause coverage can be measured separately.
- In *hil-data-43*, two possessive links share a single extracted span. Retain both links when reviewing the annotation. Count the phrase once when measuring distinct inputs.

### Normalization candidates

Compare *lomigo* in *hil-data-10* and *hil-data-11* with *lomiigo* in *van-data-14*. Compare *okokodi* in *hil-data-42* with *okoGokoodi* in *hil-data-43*. Check *Nigijoa* in *hil-data-64* for the internal consonant spelling. These are review candidates. A parser failure alone cannot justify adding `StandardForm`.

## 5. Recording a development decision

For each reviewed case, record the sentence ID, head and possessor token IDs, input spelling, intended tree and supporting evidence. Preserve the original FORM. If a normalization is warranted, regenerate the source table and inspect the diff. If the issue concerns GF, add a minimal positive control and a contrasting case before changing the rule. Promote an observation in the [curated TSV](kbc-complex.tsv) only after deciding which analysis should be required.
