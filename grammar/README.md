# Kadiwéu GF noun metaparadigms

This bundle revises the Kadiwéu concrete syntax using the manually edited
GraKbc(6).gf supplied for this task and carries forward the n-initial
third-person rule from the latest project OperKbc.gf.

## Entry constructors

Regular bound masculine and feminine nouns now use two concise wrappers:

    House = kbcBoundMasc "iGeladi" "iGelatedi" ;
    Canoe = kbcBoundFem "watece" "wateceli" ;

The wrappers encode boundness and gender, while kbcNounAuto handles the
possessive paradigm. It inspects the initial segment of the lemma and the
explicit plural base independently: i selects the I-initial paradigm, the
other vowels a/e/o/u select the V-initial paradigm, and consonants select
the C-initial paradigm. The consonant pathway retains the n-initial
third-person deletion (l+n -> n). Plural formation remains explicit.

The underlying properties remain separate. kbcNounAuto accepts a
KBC_POSSESSIBILITY value and a KBC_GENDER value independently. Nouns with a
lexically exceptional possessive series can use kbcNounWithPossessive with a
custom selector rather than forcing their forms into a regular onset class.

River is optional-possession: the UD treebank contains bare weiigi as an NP.
Its lexically specified possessor forms are iniweiigi, Ganiweiigi, niweiigi,
and Goniweiigi. The third-person form is niweiigi. The source TBP JSON records
the surface token niweiigi with the segmentation n + weiigi and MGloss=Ant-lake.
This segmentation is not a surface form; the source gloss is reported without
reinterpreting it or equating it with the possessive paradigm. The constructor
applies the same prefix pattern to the explicit plural base weiicitedi; verify
those plural possessed forms
against a dictionary entry or speaker data.

The existing kbcNoun remains the fallback for lexemes whose possessive
forms are still entered individually. kbcNounPluralOnly remains a distinct
number-defective constructor for Milk; its boundness and lack of singular
forms are separate restrictions. Its onset-sensitive prefix paradigm uses the same automatic selector.

## Changes in this bundle

Bound lexicon entries with regular prefix realization now use only
kbcBoundMasc or kbcBoundFem; the onset-specific noun constructors were
removed from the entry-writing interface. The paired lemma and plural forms
are not repeated in a nested possessive-helper call. The attachment's manual
entries and comments were retained, and the accidental uppercase
KbcNounC spelling in Branch was corrected to the lower-case smart wrapper.
Unresolved lexical and plural forms remain marked as TODO.

## Run the regression test

From the bundle root, run either the descriptive name or the backward-compatible
name used by the earlier regression suite:

    GF=/path/to/gf ./testfiles/test-kbc-metaparadigms.sh
    GF=/path/to/gf ./testfiles/test-kbc-possessive-paradigms.sh

For example, if GF is on PATH, run:

    ./testfiles/test-kbc-metaparadigms.sh

Both script names run the same suite; the older possessive-paradigms name is a
small wrapper around the metaparadigms test. The updated suite retains every
assertion from the earlier possessive regression script, adapting only the
constructor calls to the new API. It still checks the generated C-, V-, and
I-initial forms; parsing iGeladi, liGeladi, João liGeladi, and liGeladi João;
Milk generation and parsing; and waaca lotiidi. It also checks n-initial
deletion, all supported vowel onsets, independent onset selection for lemma
and plural, noun class and gender, River's bare parse and its four specified singular
possessor forms, and rejects bare parses for bound nouns and singular parses
for Milk.

Compilation currently reports warnings for three concrete functions from the attached file that are not declared in the bundled abstract lexicon: Brother_Of_Man, Sister_Of_Man, and Sister_Of_Woman. These pre-existing lexicon/abstract mismatches are retained rather than changing the shared abstract or other language concrete syntaxes in this task.
