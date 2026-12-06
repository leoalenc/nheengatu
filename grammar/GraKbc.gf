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

    -- Griffiths (2002), s.v. dibixoǥo: sg dibixoǥo, pl dibixodi.
    Ant = kbcNoun "dibixoGo" "dibixodi" "TODO_ANT_P1" "TODO_ANT_P3" "TODO_ANT_P1_PL" "TODO_ANT_P3_PL" ;
    Antonio = properNameKbc "Antônio" ;
    John = properNameKbc "João" ;
    Peter = properNameKbc "Pedilo" ;
    Beak = kbcMissingNoun ;
    Bird = kbcMissingNoun ;
    Blood = kbcMissingNoun ;
    Boy = kbcNoun "niganigawanigi" "TODO_BOY_PL" "TODO_BOY_P1" "TODO_BOY_P3" "TODO_BOY_P1_PL" "TODO_BOY_P3_PL" ;
    Branch = kbcMissingNoun ;
    -- Griffiths (2002), s.v. nioxoa: plural nioxoadipi.
    Brother_Of_Woman = kbcNoun "nioxoa" "nioxoadipi" "TODO_BROTHER_P1" "TODO_BROTHER_P3" "TODO_BROTHER_P1_PL" "TODO_BROTHER_P3_PL" ;
    -- Possessive root watece; citation forms retain the ni- prefix.
    Canoe = kbcNounSmart "niwatece" "niwateceli" (kbcPossessiveC "watece" "wateceli") KbcFem ;
    Child = kbcMissingNoun ;
    -- Griffiths (2002), s.v. nigotaǥa: plural nigotadi.
    City = kbcNoun "nigotaGa" "nigotadi" "TODO_CITY_P1" "TODO_CITY_P3" "TODO_CITY_P1_PL" "TODO_CITY_P3_PL" ;
    -- Griffiths (2002), s.v. waaca: plural wacali.
    Cow = kbcNoun "waaca" "wacali" "TODO_COW_P1" "TODO_COW_P3" "TODO_COW_P1_PL" "TODO_COW_P3_PL" ;
    -- In the UD treebank, loigi (SG) and loigipodi (PL) have lemma oigi;
    -- both are masculine. Godoigi ('our community') has lemma oiigi and
    -- Number[psor]=Plur. Use oigi as the stem here because it generates the
    -- attested surface forms loigi, Godoigi, and loigipodi. Reconcile the
    -- oiigi lemma assigned to Godoigi with the XFST/Griffiths spelling.
    Community = kbcNounSmart "oigi" "oigipodi" (kbcPossessiveV "oigi" "oigipodi") KbcMasc ;
    Door = kbcMissingNoun ;
    Dove = kbcMissingNoun ;
    Egg = kbcNoun "getedi" "nigetedi" "TODO_EGG_P1" "ligetedi" "TODO_EGG_P1_PL" "TODO_EGG_P3_PL" ;
    -- Griffiths (2002), s.v. noǥojegi: sg noGojegi, pl noGojedi.
    Fish = kbcNoun "noGojegi" "noGojedi" "TODO_FISH_P1" "TODO_FISH_P3" "TODO_FISH_P1_PL" "TODO_FISH_P3_PL" ;
    -- Griffiths (2002), s.v. weenigi: plural weenaGa.
    Food = kbcNounSmart "weenigi" "weenaGa" (kbcPossessiveC "weenigi" "weenaGa") KbcMasc ;
    -- Griffiths (2002), s.v. nelokodi: plural nelokododipi.
    Grandfather = kbcNoun "nelokodi" "nelokododipi" "TODO_GRANDFATHER_P1" "TODO_GRANDFATHER_P3" "TODO_GRANDFATHER_P1_PL" "TODO_GRANDFATHER_P3_PL" ;
    -- Griffiths' bound root acilo is vowel-initial. The lexicon records
    -- yacilo 'my head', lacilo 'his/her head', and plural acilodi forms.
    -- Requires Head to be added to the abstract SimpleKind list in Cont.gf.
    Head = kbcNounSmart "acilo" "acilodi" (kbcPossessiveV "acilo" "acilodi") KbcMasc ;
    Hog_Plum = kbcMissingNoun ;
    -- Possessive root omiigo; citation forms retain the l- prefix.
    Hook = kbcNounSmart "lomiigo" "lomiigoli" (kbcPossessiveV "omiigo" "TODO_HOOK_POSS_PL") KbcFem ;
    House = kbcNounSmart "Geladi" "Gelatedi" (kbcPossessiveC "Geladi" "Gelatedi") KbcMasc ;
    Husband = kbcNounSmart "lodawa" "TODO_HUSBAND_PL" (kbcPossessiveV "odawa" "TODO_HUSBAND_POSS_PL") KbcMasc ;
    Joanna = properNameKbc "Joana" ;
    Knife = kbcNounSmart "lodajo" "TODO_KNIFE_PL" (kbcPossessiveV "odaajo" "TODO_KNIFE_POSS_PL") KbcMasc ;
    Language = kbcMissingNoun ;
    Life = kbcMissingNoun ;
    Man = kbcMissingNoun ;
    Maria = properNameKbc "Maria" ;
    Milk = kbcNoun "lotiidi" "TODO_MILK_PL" "TODO_MILK_P1" "TODO_MILK_P3" "TODO_MILK_P1_PL" "TODO_MILK_P3_PL" ;
    Nest = kbcMissingNoun ;
    -- Griffiths (2002), s.v. naigi: plural naicoli.
    Path = kbcNoun "naigi" "naicoli" "TODO_PATH_P1" "TODO_PATH_P3" "TODO_PATH_P1_PL" "TODO_PATH_P3_PL" ;
    Pedro = properNameKbc "Pedilo" ;
    -- Griffiths (2002:85): iwigo 'my spirit', liwigo 'his/her spirit',
    -- Godiwigo 'our spirit'. Root iwigo; 1SG i- coalesces with root-initial i.
    Picture = kbcNounSmart "niwigo" "niwicidi" (kbcPossessiveIInitial "iwigo" "iwicidi") KbcMasc ;
    Pit = kbcMissingNoun ;
    Pumpkin = kbcMissingNoun ;
    River = kbcNoun "weiigi" "TODO_RIVER_PL" "TODO_RIVER_P1" "TODO_RIVER_P3" "TODO_RIVER_P1_PL" "TODO_RIVER_P3_PL" ;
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
    Daughter_Of_Man = kbcNounSmart "iona" ("ionigipi" | "ionaGa") (kbcPossessiveIInitial "iona" ("ionigipi" | "ionaGa")) KbcFem ;
    Son_Of_Man = kbcNounSmart "ionigi" "ionigipi" (kbcPossessiveIInitial "ionigi" "ionigipi") KbcMasc ;
    Son_Of_Woman = kbcNounSmart "ionigi" "ionigipi" (kbcPossessiveIInitial "ionigi" "ionigipi") KbcMasc ;
    Daughter_Of_Woman = kbcNounSmart "iona" ("ionigipi" | "ionaGa") (kbcPossessiveIInitial "iona" ("ionigipi" | "ionaGa")) KbcFem ;
    Stone = kbcNoun "wetiGa" "wetiadi" "TODO_STONE_P1" "TODO_STONE_P3" "TODO_STONE_P1_PL" "TODO_STONE_P3_PL" ;
    Street = kbcMissingNoun ;
    Tapioca_Cake = kbcNoun "biju" "bejoli" "TODO_CAKE_P1" "TODO_CAKE_P3" "TODO_CAKE_P1_PL" "TODO_CAKE_P3_PL" ;
    -- Griffiths (2002), s.v. ǥatodi: plural Gatotitedi.
    Toucan = kbcNoun "Gatodi" "Gatotitedi" "TODO_TOUCAN_P1" "TODO_TOUCAN_P3" "TODO_TOUCAN_P1_PL" "TODO_TOUCAN_P3_PL" ;
    -- Griffiths (2002), s.v. niale: plural nialeli.
    Tree = kbcNoun "niale" "nialeli" "TODO_TREE_P1" "TODO_TREE_P3" "TODO_TREE_P1_PL" "TODO_TREE_P3_PL" ;
    Water = kbcMissingNoun ;
    -- The XFST distinguishes homophonous roots by sense and gender.
    Wife = kbcNounSmart "lodawa" ("lodawadi" | "lodawadipi") (kbcPossessiveV "odawa" "TODO_WIFE_POSS_PL") KbcFem ;
    Woman = kbcNoun "iwaalo" "iwalepodi" "TODO_WOMAN_P1" "TODO_WOMAN_P3" "TODO_WOMAN_P1_PL" "TODO_WOMAN_P3_PL" ;
    Word = kbcNounSmart "lotaGa" "TODO_WORD_PL" (kbcPossessiveV "otaGa" "TODO_WORD_POSS_PL") KbcMasc ;
}
