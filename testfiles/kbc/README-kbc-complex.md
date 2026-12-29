# Determiner-bearing possessors

The abstract constructor `mkPsorNP : NonDeitic -> Psor` retains the inner determiner and inherits number from its NP. The older constructors still handle simple and implicitly possessed nouns. The Kadiwéu concrete uses a separate string field for classified possessors. Silent determiners and proper names cannot supply that field. This prevents duplicate bare analyses and keeps *aca Maria looligi* from being reinterpreted with *aca* modifying *Maria*. This restriction is a modeling choice for the present fragment.

## Applying the change

The archive contains a standalone grammar snapshot and a patch for an existing checkout. Use the patch to preserve local lexical edits. From the repository root, supply the actual path to the extracted patch.

```bash
git apply --check ~/Downloads/kbc-nested/nested-possessors.patch
git apply ~/Downloads/kbc-nested/nested-possessors.patch
```

The patch changes five GF modules only. Copy the testfiles separately. The snapshot uses the supplied December 19 GraKbc and Cont and the earlier supporting modules. Compare any local differences before replacing files.

## Running the tests

From the extracted directory or nheengatu directory run

```bash
python3 testfiles/kbc/test-kbc-complex.py --verbose --report local-complex.tsv
```

The runner compiles Kadiwéu and Portuguese with GF 3.12. Positive rows require a specific tree and allow additional readings. A nonempty por field requires a Portuguese translation of that tree. Negative rows reject any complete parse. Observations are unscored. Original spellings are diagnostic. The source table incorporates the reported StandardForm change for ped-gramm-17 on top of treebank v7.

## Reading the results

The reference run gave 45 passes, zero failures and 22 observations. The 67 rows include seven added controls. Two former observations are mandatory. In ped-gramm-17, *ica loiigi ijo nigaanigi* has Community as head and Boy as possessor. Both classifier roots survive. The constructed alternate order is also accepted. In van-data-30 the inner possessor is itself possessed. The test requires one Wife reading of *niGijo lodaajo ajo lodawa*.

The new parse of *ijoa nigetedi liwigo* (van-data-42) makes Picture the head. UD assigns that role to Egg. This remains an observation because the intended attachment is missing. Review the distinction between bare and possessed forms and the source interpretation before promoting it.

Portuguese uses the genitive form of the inner NP. Nheengatu places the inner determiner before the absolute noun form. Both languages can obscure classifier distinctions. Reverse parsing may therefore return many trees. This extension allows a NonDeitic possessor and does not admit unrestricted recursive Item embedding.

## Updating the sources

Run `python3 testfiles/kbc/extract-kbc-complex.py TREEBANK.conllu --output new-sources.tsv` and review the differences before editing the curated TSV. For each qualifying nmod:poss link the extractor keeps the contiguous nominal subtree and applies StandardForm token by token, then adjusts initial determiner capitalization for GF.
