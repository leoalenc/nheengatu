# Kadiwéu GF noun metaparadigms

This bundle revises the Kadiwéu concrete syntax using the manually edited
GraKbc(4).gf supplied for this task and carries forward the n-initial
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
KBC_POSSESSIBILITY value and a KBC_GENDER value independently, so an
optional-possession noun can use the same automatic onset selection:

    River = kbcNounAuto KbcOptional "weiigi" "weiicitedi" KbcMasc ;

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

From the bundle root:

    GF=/path/to/gf ./testfiles/test-kbc-metaparadigms.sh

For example, if GF is on PATH, run:

    ./testfiles/test-kbc-metaparadigms.sh

The script compiles the grammar and checks every ASCII vowel onset, the C-
and n-initial paradigms, independent classification of lemma and plural, bound and optional possession, gender values, plural-only Milk,
core parsing analyses, and both possessor orders.

Compilation currently reports warnings for three concrete functions from the attached file that are not declared in the bundled abstract lexicon: Brother_Of_Man, Sister_Of_Man, and Sister_Of_Woman. These pre-existing lexicon/abstract mismatches are retained rather than changing the shared abstract or other language concrete syntaxes in this task.
