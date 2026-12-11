-- GrammYEP Kadiweu concrete syntax.
-- Structural coverage follows the current abstract Lex. TODO strings mark
-- lexical or morphological forms that still need confirmation from sources.
concrete GraKbc of Lex = open Oper, OperKbc in {
  flags coding=utf8 ;

  lincat
    Comment = EXPR ;
    Polarity = EXPR ;
    Kind, SimpleKind = KBC_KIND ;
    PossKind = KBC_POSSKIND ;
    Quality, Property = KBC_QUAL ;
    Location = KBC_LOCATION ;
    State = KBC_STATE ;
    Item, Deitic = KBC_ITEM ;
    Psor = KBC_PSOR ;
    NonDeitic = KBC_NONDEITIC ;
    PossPro = KBC_POSSPRO ;
    Num = KBC_NUM ;

  lin
    Pred pol item st = {
      s = item.s ++ pol.s ++ st.s ! item.n ! item.p
    } ;
    StageLevelState qual = {s = qual.s ; l = Stage} ;
    IndLevelState qual = {s = qual.s ; l = Ind} ;
    Mod qual kind = {
      s = table {Sg => qual.s ! Sg ! P3 ++ kind.s ! Sg ; Pl => qual.s ! Pl ! P3 ++ kind.s ! Pl} ;
      poss = kind.poss ; g = kind.g
    } ;
    Very adj = {s = table {Sg => table {_ => "TODO_INTENSIFIER" ++ adj.s ! Sg ! P3} ; Pl => table {_ => "TODO_INTENSIFIER" ++ adj.s ! Pl ! P3}}} ;

    Poss psor psum = {
      s = psum.det ++ kbcPossessorPossessum psor.s (kbcPossessumWithPossessorNumber psum psum.n psor.n P3) ;
      n = psum.n ; p = P3
    } ;
    -- Poss_ is a possessed nominal with the possessor realized on the noun,
    -- not an external possessor phrase. The empty s field of KBC_POSSPRO is
    -- intentionally composed here so PGF preserves the possessor analysis;
    -- pf selects the noun's whole-word possessive form.
    Poss_ pro noun = {
      s = table {Sg => pro.s ++ noun.poss ! Sg ! pro.pf ; Pl => pro.s ++ noun.poss ! Pl ! pro.pf} ;
      g = noun.g
    } ;
    mkPsor num sk = {s = num.s ++ sk.s ! num.n ; n = num.n} ;
    mkPsor_ num pk = {s = num.s ++ pk.s ! num.n ; n = num.n} ;
    mkKind sk = sk ;
    mkKind_ pk = kbcAsKind pk ;
    mkItemDeitic pron = pron ;
    mkItemNonDeitic np = {s = np.s ; n = np.n ; p = P3} ;
    mkPropLoc loc = kbcQuality loc.s ;
    mkPropQual qual = qual ;

    Yes = {s = ""} ;
    No = {s = "aG"} ;
    Here = kbcLocation "TODO_HERE" ;
    There = kbcLocation "TODO_THERE" ;
    On = \item -> kbcLocation (item.s ++ " TODO_ON") ;
    In = \item -> kbcLocation (item.s ++ " TODO_IN") ;
    With = \item -> kbcLocation (item.s ++ " TODO_WITH") ;
    Near = \item -> kbcLocation (item.s ++ " TODO_NEAR") ;

    SG = {s = "" ; n = Sg} ;
    PL = {s = "" ; n = Pl} ;
    TheSG = kbcDeterminer Sg "" ;
    ThePL = kbcDeterminer Pl "" ;
    This = kbcDeterminer Sg "ica" ;
    That = kbcDeterminer Sg "ajo" ;
    These = kbcDeterminer Pl "TODO_DEMONSTRATIVE_PL" ;
    Those = kbcDeterminer Pl "TODO_DEMONSTRATIVE_PL" ;

    He = {s = "TODO_HE" ; n = Sg ; p = P3} ;
    She = {s = "TODO_SHE" ; n = Sg ; p = P3} ;
    It = {s = "TODO_IT" ; n = Sg ; p = P3} ;
    They = {s = "TODO_THEY" ; n = Pl ; p = P3} ;
    We = {s = "TODO_WE" ; n = Pl ; p = P1} ;
    I = {s = "TODO_I" ; n = Sg ; p = P1} ;
    YouSG = {s = "TODO_YOU_SG" ; n = Sg ; p = P2} ;
    YouPL = {s = "TODO_YOU_PL" ; n = Pl ; p = P2} ;

    My = {s = "" ; n = Sg ; p = P1 ; pf = KbcP1Sg} ;
    Our = {s = "" ; n = Pl ; p = P1 ; pf = KbcP1Pl} ;
    YourSG = {s = "" ; n = Sg ; p = P2 ; pf = KbcP2Sg} ;
    YourPL = {s = "" ; n = Pl ; p = P2 ; pf = KbcP2Pl} ;
    His = {s = "" ; n = Sg ; p = P3 ; pf = KbcP3Sg} ;
    Her = {s = "" ; n = Sg ; p = P3 ; pf = KbcP3Sg} ;
    Its = {s = "" ; n = Sg ; p = P3 ; pf = KbcP3Sg} ;
    Their = {s = "" ; n = Pl ; p = P3 ; pf = KbcP3Pl} ;

    Alive = kbcQuality "TODO_ALIVE" ;
    Beautiful = kbcQuality "libinienigi" ;
    Cheap = kbcQuality "TODO_CHEAP" ;
    Delicious = kbcQuality "TODO_DELICIOUS" ;
    Dirty = kbcQuality "napioi" ;
    Expensive = kbcQuality "TODO_EXPENSIVE" ;
    Good = kbcQuality "TODO_GOOD" ;
    Happy = kbcQuality "ninitibeci" ;
    Hard = kbcQuality "dakake" ;
    Heavy = kbcQuality "TODO_HEAVY" ;
    Hot = kbcQuality "dapicoGo" ;
    New = kbcQuality "TODO_NEW" ;
    Red = kbcQuality "ixagodi" ;
    Round = kbcQuality "TODO_ROUND" ;
    Strong = kbcQuality "TODO_STRONG" ;

    -- kbcNoun is the explicit-form fallback for nouns whose possessive paradigms are not yet established.
    -- Griffiths (2002), s.v. dibixoǥo: sg dibixoǥo, pl dibixodi.
    Ant = kbcNoun KbcOptional "dibixoGo" "dibixodi" "TODO_ANT_P1" "TODO_ANT_P3" "TODO_ANT_P1_PL" "TODO_ANT_P3_PL" ;
    Antonio = properNameKbc "Antônio" ;
    John = properNameKbc "João" ;
    Peter = properNameKbc "Pedilo" ;
    Beak = kbcMissingNoun ;
    Bird = kbcMissingNoun ;
    Blood = kbcMissingNoun ;
    Boy = kbcNoun KbcOptional "nigaanigawaanigi" "TODO_BOY_PL" "TODO_BOY_P1" "TODO_BOY_P3" "TODO_BOY_P1_PL" "TODO_BOY_P3_PL" ;
    Branch = kbcBoundFem "biwe" "biwedi" ;
    -- Griffiths (2002), s.v. nioxoa: plural nioxoadipi.
    Brother_Of_Woman = kbcBoundMasc "nioxoa" "nioxoadipi" ;
    -- Lemma/plural from the GF lexicon; n-/ni- neutral-possessor forms are
    -- intentionally deferred. The same lemma/plural feed the C paradigm.
    Brother_Of_Man = kbcBoundMasc "nioxoa" "nioxoadipi" ;
    Sister_Of_Woman = kbcBoundFem "niwaalo" "niwaalepodi" ;
    Sister_Of_Man = kbcBoundFem "niwaalo" "niwaalepodi" ;
    Canoe = kbcBoundFem "watece" "wateceli" ;
    Child = kbcMissingNoun ;
    -- Griffiths (2002), s.v. nigotaǥa: plural nigotadi.
    City = kbcBoundFem "nigotaGa" "nigotadi" ;
    -- Griffiths (2002), s.v. waaca: plural wacali.
    Cow = kbcNoun KbcOptional "waaca" "wacali" "TODO_COW_P1" "TODO_COW_P3" "TODO_COW_P1_PL" "TODO_COW_P3_PL" ;
    -- In the UD treebank, loigi (SG) and loigipodi (PL) have lemma oigi;
    -- both are masculine. Godoigi ('our community') has lemma oiigi and
    -- Number[psor]=Plur. Use oigi as the stem here because it generates the
    -- attested surface forms loigi, Godoigi, and loigipodi. Reconcile the
    -- oiigi lemma assigned to Godoigi with the XFST/Griffiths spelling.
    Community = kbcBoundMasc "oigi" "oigipodi" ;
    Door = kbcMissingNoun ;
    Dove = kbcMissingNoun ;
    Egg = kbcBoundMasc "getegi" "getedi" ;
    -- Griffiths (2002), s.v. noǥojegi: sg noGojegi, pl noGojedi.
    Fish = kbcNoun KbcOptional "noGojegi" "noGojedi" "TODO_FISH_P1" "TODO_FISH_P3" "TODO_FISH_P1_PL" "TODO_FISH_P3_PL" ;
    -- Griffiths (2002), s.v. weenigi: plural weenaGa.
    Food = kbcBoundMasc "weenigi" "weenaGa" ;
    -- Griffiths (2002), s.v. nelokodi: plural nelokododipi.
    Grandfather = kbcBoundMasc "nelokodi" "nelokododipi" ;
    -- Griffiths' bound root acilo is vowel-initial. The automatic paradigm
    -- selects y- before this stem and uses the explicit plural acilodi.
    Head = kbcBoundMasc "acilo" "acilodi" ;
    Hog_Plum = kbcMissingNoun ;
    -- The automatic paradigm selects l- before this vowel-initial root; the
    -- plural form still needs a verified lemma-level entry.
    Hook = kbcBoundFem "omiigo" "omiigoli" ;
    House = kbcBoundMasc "iGeladi" "iGelatedi" ;
    Husband = kbcBoundMasc "odawa" "odawadi" ;
    Joanna = properNameKbc "Joana" ;
    Knife = kbcBoundMasc "odaajo" "odaajoli" ;
    -- nioladi niolatedi 
    Language = kbcBoundMasc "ioladi" "iolatedi" ;
    Life = kbcMissingNoun ;
    Man = kbcMissingNoun ;
    Maria = properNameKbc "Maria" ;
    -- UD lemma otiidi; lotiidi is attested as Number=Plur and Person[psor]=3.
    -- This plurale tantum has no unpossessed or singular form. Gender is
    -- unknown because agreement is neutralized in the plural.
    -- The automatic onset selector recognizes the vowel-initial plural stem
    -- (Griffiths 2002:337).
    Milk = kbcNounPluralOnly KbcBound "otiidi" ;
    Nest = kbcMissingNoun ;
    -- Griffiths (2002), s.v. naigi: plural naicoli.
    Path = kbcBoundMasc "naigi" "naicoli" ;
    Pedro = properNameKbc "Pedilo" ;
    -- Griffiths (2002:85) gives iwigo/iwicidi; niwigo/niwicidi are not
    -- entered here because the n-/ni- series is deferred. The I-initial
    -- paradigm generates iwigo, liwigo, and Godiwigo from these forms.
    Picture = kbcBoundMasc "iwigo" "iwicidi" ;
    Pit = kbcMissingNoun ;
    Pumpkin = kbcMissingNoun ;
    -- UD treebank: bare weiigi occurs as an NP. The supplied possessive
    -- paradigm has iniweiigi (1SG), Ganiweiigi (2nd person), niweiigi
    -- (3rd person), and Goniweiigi (1PL). In the source TBP JSON, the token
    -- niweiigi is segmented as n + weiigi and glossed Ant-lake. The segment
    -- sequence is not a surface form; the source analysis is preserved here
    -- without reinterpreting Ant. The same prefix rule applies to
    -- the explicit plural base; verify its outputs against a source.
    River = kbcNounWithPossessive KbcOptional "weiigi" "weiicitedi" KbcMasc kbcPossessiveRiver ;
    Seed = kbcMissingNoun ;
    -- The parent's gender distinguishes Nheengatu terms, but is irrelevant
    -- in Portuguese, English, and Kadiwéu; the possessor phrase identifies
    -- the parent. Thus each abstract pair shares one Kadiwéu paradigm.
    -- XFST/Griffiths distinguishes ionigi 'son' (masc.) from iona 'daughter'
    -- (fem.). The UD treebank lemmatizes the attested plural forms lionigipi,
    -- lionaGa, and leonigipi as iona, including examples translated both as
    -- 'sons' and 'daughters'. The explicit plural bases below reflect the
    -- dictionary and attested forms; leonigipi remains a treebank variant
    -- whose relation to the XFST roots needs further analysis.
    Daughter_Of_Man = kbcBoundFem "iona" ("ionigipi" | "ionaGa") ;
    Son_Of_Man = kbcBoundMasc "ionigi" "ionigipi" ;
    Son_Of_Woman = kbcBoundMasc "ionigi" "ionigipi" ;
    Daughter_Of_Woman = kbcBoundFem "iona" ("ionigipi" | "ionaGa") ;
    Stone = kbcNoun KbcOptional "wetiGa" "wetiadi" "TODO_STONE_P1" "TODO_STONE_P3" "TODO_STONE_P1_PL" "TODO_STONE_P3_PL" ;
    -- niladigodi niladigotiidi subst masc rua dele
    -- só na cidade
    -- ladigodi rua da cidade
    Street = kbcBoundMasc "ladigodi" "ladigotiidi" ;
    Tapioca_Cake = kbcNoun KbcOptional "biju" "bejoli" "TODO_CAKE_P1" "TODO_CAKE_P3" "TODO_CAKE_P1_PL" "TODO_CAKE_P3_PL" ;
    -- Griffiths (2002), s.v. ǥatodi: plural Gatotitedi.
    Toucan = kbcNoun KbcOptional "Gatodi" "Gatotitedi" "TODO_TOUCAN_P1" "TODO_TOUCAN_P3" "TODO_TOUCAN_P1_PL" "TODO_TOUCAN_P3_PL" ;
    -- Griffiths (2002), s.v. niale: plural nialeli.
    Tree = kbcNoun KbcOptional "niale" "nialeli" "TODO_TREE_P1" "TODO_TREE_P3" "TODO_TREE_P1_PL" "TODO_TREE_P3_PL" ;
    Water = kbcMissingNoun ;
    -- The XFST distinguishes homophonous roots by sense and gender.
    Wife = kbcBoundFem "odawa" "TODO_WIFE_PL" ;
    Woman = kbcNoun KbcOptional "iwaalo" "iwalepodi" "TODO_WOMAN_P1" "TODO_WOMAN_P3" "TODO_WOMAN_P1_PL" "TODO_WOMAN_P3_PL" ;
    Word = kbcBoundMasc "otaGa" "TODO_WORD_PL" ;
}
