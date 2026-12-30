# Plural possessors in the brother examples

## Decision

Use *ne kiwira-itá nheenga puranga* as a constructed positive for the plural reading. Keep *ne kiwira nheenga puranga* as its singular control. The property predicate is an adaptation. Neither test is a quotation of the source clause.

| Test | Portuguese equivalents in GraPor-Pos.txt | Intermediate possessor |
|---|---|---|
| yrl-p073 | por-p042, por-p045, por-p088, por-p091 | singular |
| yrl-p134 | por-p221, por-p222, por-p223, por-p224 | plural |

Both groups test *língua* and *palavra*, each with *seu* or *teu* inflected for number. In the intended interpretation, *YourSG* identifies one addressee and *PL* counts the brothers. The head remains singular. The possessive *seus* allows other readings too. Test membership of the intended analysis and generation in both directions. Do not require a unique parse.

```gf
Pred Yes
  (Poss (mkPsor_ PL (Poss_ YourSG Brother_Of_Woman))
        (TheSG (mkKind Language)))
  (IndLevelState (mkPropQual Beautiful))
```

Replace Language with Word for the other lexical reading. The two trees above are representative. Classifier and possessor alternatives yield 112 distinct analyses for yrl-p134 in the #15 grammar. Each pair of Portuguese possessive variants contributes the same 56 trees for its noun.

## Evidence and limits

Aline da Cruz (2011), [p. 184, example (271)](https://www.lotpublications.nl/Documents/280_fulltext.pdf#page=210), segments *ne-kiwira ta-nheenga* with a third-person plural prefix. Her Portuguese translation refers to advice from the addressee’s older brothers. [Appendix III, p. 594](https://www.lotpublications.nl/Documents/280_fulltext.pdf#page=620) instead gives *ne-kiwira ita nheenga* with explicit plural marking. Compare the mother and younger-brother clauses on pp. 593–594. The appendix passage belongs to [Kurupira, p. 581](https://www.lotpublications.nl/Documents/280_fulltext.pdf#page=607), narrated by Isabel Cordeiro in October 2009. The Baré source label on (271) is compatible with this attribution but does not uniquely identify a recording. The verb forms also differ. Treat a segmentation error in (271) as a hypothesis.

Cruz’s lexicon specifies an older brother relative to a woman. Brother_Of_Woman leaves seniority implicit. Language and Word capture the existing grammar's lexical alternatives. In the original narrative, advice is a contextually appropriate interpretation. No lexical entry for advice was added.

## Historical cases

- yrl-p072 (release 128, *aintá*) and yrl-p074 (release 132, *ta*) leave the active suite. Their sentence texts are recoverable from b06eed0 and the corresponding commands in attic/GraYrl-Pos.gfs. Neither has been reclassified as a negative. Both produced the same 112 trees, including a singular brother and an additional Their. The appendix does not independently motivate the substitution of *aintá*.
- Release 130 retains its link to yrl-p073. The new adaptation has a fresh ID and no inherited TBP alignment.
- Keep por-p041, por-p044, por-p087 and por-p090 as independent Portuguese modifier tests under #15. They supply no evidence for an additional referent in the Cruz passage. They retain the 112 historical analyses in the multilingual union.
- Possessive doubling is deferred to #33. Do not infer that all occurrences of *ta* before a noun represent the plural particle.

## Reproduction

Run `python3 testfiles/run.py --coverage --regressions` and `python3 testfiles/provenance.py` from the project root. Historical data are never rewritten by these commands.
