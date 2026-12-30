-- GrammYEP Kadiweu concrete syntax.
-- Structural coverage follows the current abstract Lex. TODO strings mark
-- lexical or morphological forms that still need confirmation from sources.
concrete GraKbc of Lex = open Prelude, Oper, OperKbc in {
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
    Classifier = KbcClassifier ;

  lin
    Pred pol item st = {
      s = item.s ++ pol.s ++ st.s ! item.n ! item.p
    } ;
    StageLevelState qual = {s = qual.s ; l = Stage} ;
    IndLevelState qual = {s = qual.s ; l = Ind} ;
    Mod qual kind = {
      s = table {Sg => qual.attr ++ kind.s ! Sg ; Pl => qual.attr ++ kind.s ! Pl} ;
      allowDetPsor = kind.allowDetPsor ; poss = kind.poss ; g = kind.g
    } ;
    Very adj = {
      s = \\n,p => "TODO_INTENSIFIER" ++ adj.s ! n ! p ;
      attr = "TODO_INTENSIFIER" ++ adj.attr
    } ;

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
    mkPsorNP np = {s = np.psorS ; n = np.n} ;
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
    ProxClassifierSG classifier kind = kbcClassifierDeterminer Proximal Sg classifier kind ;
    ClassifierSG classifier kind = kbcClassifierDeterminer Unmarked Sg classifier kind ;
    ProxClassifierPL classifier kind = kbcClassifierDeterminer Proximal Pl classifier kind ;
    ClassifierPL classifier kind = kbcClassifierDeterminer Unmarked Pl classifier kind ;
    Standing = kbcStandingClassifier ;
    Sitting = kbcSittingClassifier ;
    Coming = kbcComingClassifier ;
    Lying = kbcLyingClassifier ;
    GoingAway = kbcGoingAwayClassifier ;
    Absent = kbcAbsentClassifier ;
    This = kbcDeterminer Sg nonExist ;
    That = kbcDeterminer Sg nonExist ;
    These = kbcDeterminer Pl nonExist ;
    Those = kbcDeterminer Pl nonExist ;

    He = {s = "TODO_HE" ; n = Sg ; p = P3} ;
    She = {s = "TODO_SHE" ; n = Sg ; p = P3} ;
    It = {s = "TODO_IT" ; n = Sg ; p = P3} ;
    They = {s = "TODO_THEY" ; n = Pl ; p = P3} ;
    We = {s = "TODO_WE" ; n = Pl ; p = P1} ;
    I = {s = "ee" ; n = Sg ; p = P1} ;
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
    -- hil-data-2, hil-data-32 and van-data-29.
    Happy = kbcPredicate "ninitibeci"
      "TODO_HAPPY_1SG" "TODO_HAPPY_2SG" "ninitibeci"
      "TODO_HAPPY_1PL" "TODO_HAPPY_2PL" "ninitibigiwaji" ;
    Hard = kbcQuality "dakake" ;
    -- UD Kadiweu-Unicamp van-data-58, hil-data-52, ped-gramm-4, van-data-39.
    Heavy = kbcPredicate "TODO_HEAVY_ATTR"
      (variants {"idiwaaGadi" ; "idiwaGadi"}) "TODO_HEAVY_AGREEMENT"
      (variants {"iwaaGadi" ; "iwaGadi"})
      "TODO_HEAVY_AGREEMENT" "TODO_HEAVY_AGREEMENT"
      (variants {"iwaaGadi" ; "iwaGadi"}) ;
    Hot = kbcQuality "dapicoGo" ;
    New = kbcQuality "TODO_NEW" ;
    -- TBP idixagodi, estar vermelho. Keep the lexical 2SG alternation.
    Red = kbcPredicate "ixagodi"
      "idixagodi" "Gadixagoti" "ixagodi"
      "idixagoditiwaji" "Gadixagoditiwaji" "ixagoditiwaji" ;
    Round = kbcQuality "TODO_ROUND" ;
    Strong = kbcQuality "TODO_STRONG" ;

    -- kbcNoun is the explicit-form fallback for nouns whose possessive paradigms are not yet established.
    -- Griffiths (2002), s.v. dibixoǥo: sg dibixoǥo, pl dibixodi.
    Ant = kbcFreeMasc  "dibixoGo" "dibixodi" ;
    Antonio = properNameKbc "Antônio" ;
    John = properNameKbc "João" ;
    Peter = properNameKbc "Pedilo" ;
    Bank = kbcFreeFem "baanco" "baancotedi" ;
    Beak = kbcMissingNoun ;
    Bird = kbcMissingNoun ;
    Bird_Masc = kbcFreeMasc "ilaaGagi" "ilaaGaxodi" ;
    Bird_Fem = kbcFreeFem "ilaaGaxo" "ilaaGaxoli" ;
    Blood = kbcBoundMasc "awodi" "awodi" ; -- Griffiths lists it as masc ou fem; PL not listed in Griffiths (2002)
    Bone = kbcBoundMasc "bitagi" "bitaka" ;
    -- lioneke (e.g., Young_Woman_2 vs. Maiden) 
    Young_Woman = kbcFreeFem "nigaanake" "nigaanakeli" ; -- Port.: moça
    Young_Man = variants {
        kbcFreeMasc "lioneeGa" "lionekadi" ;
        kbcFreeMasc "lioneeGa" "lionekadipi"
    } ; -- Port.: moço, rapaz
    Boy = kbcFreeMasc "nigaanigi" "nigaanigipi" ; -- Port.: "guri", "criança" (<10 years); women's speech: niga-aanigi
    Girl = kbcFreeFem "nigaana" "nigaanigipi" ; -- Port.: "guria", "criança" (<10 years), fem. form of nigaanigi; niga-aana is the women's speech form; PL not listed in Griffiths (2002)
    --Children = kbcFreeMasc "nigaanigipawaanigi" "nigaanigipawaanigi" ; -- Port.: "criançada"; gender and PL not listed in Griffiths (2002)
    Little_Boy = kbcFreeMasc "nigaanigawaanigi" "nigaanigawaanigi" ; -- Port.: dim. form of nigaanigi; PL not listed in Griffiths (2002); ; collective ("criançada"): nigaanigipawaanigi
    Branch = kbcBoundFem "biwe" "biwedi" ;
    -- Griffiths (2002), s.v. nioxoa: plural nioxoadipi.
    Brother_Of_Woman = kbcBoundMasc "nioxoa" "nioxoadipi" ;
    -- Lemma/plural from the GF lexicon; n-/ni- neutral-possessor forms are
    -- intentionally deferred. The same lemma/plural feed the C paradigm.
    Brother_Of_Man = kbcBoundMasc "nioxoa" "nioxoadipi" ;
    Sister_Of_Woman = kbcBoundFem "niwaalo" "niwaalepodi" ;
    Sister_Of_Man = kbcBoundFem "niwaalo" "niwaalepodi" ;
    Canoe = kbcBoundFem "watece" "wateceli" ;
    -- TODO: add Child_Fem and Child_Masc to the abstract syntax and concrete syntax; add plural forms to the concrete syntax.
    Child = kbcMissingNoun ;
    -- Griffiths (2002), s.v. nigotaǥa: plural nigotadi.
    City = kbcFreeFem "nigotaGa" "nigotadi" ;
    -- Griffiths (2002), s.v. waaca: plural wacali.
    Coin = kbcFreeFem "beexo" "beexotedi" ;
    Cooked_Food = kbcBoundMasc "ooligi" "oolaGa" ;
    Stored_Food = kbcBoundMasc "boi" "boilidi" ;
    Climb = kbcBoundFem "alaGate" "alaGateli" ;
    Cow = kbcFreeFem "waaca" "wacali" ;
    -- In the UD treebank, loigi (SG) and loigipodi (PL) have lemma oigi;
    -- both are masculine. Godoigi ('our community') has lemma oiigi and
    -- Number[psor]=Plur. Use oigi as the stem here because it generates the
    -- attested surface forms loigi, Godoigi, and loigipodi. Reconcile the
    -- oiigi lemma assigned to Godoigi with the XFST/Griffiths spelling.
    Community = kbcBoundMasc "oiigi" "oiigiwepodi" ;
    Cultivated_Plot = kbcBoundMasc "ixoGotagi" "ixoGotaka" ;
    Debt = kbcBoundMasc "naalewe" "naaleweli" ;
    Door = kbcMissingNoun ;
    Dove = kbcMissingNoun ;
    Egg = kbcBoundMasc "getegi" "getedi" ;
    Enemy = kbcBoundMasc "akapetegi" "amapetedipi" ;
    Expense = kbcBoundMasc "aakatagi" "aakataka" ;
    Farm = kbcFreeFem "bajeenda" "bajeendatedi" ;
    -- TODO: irregular nouns, e.g., eiodo 'my father', eliodi 'his father', eniodo 'mother'.
    Father = kbcBoundMasc "iodi" "iododipi" ; 
    Mother = kbcBoundFem "iodo" "iododipi" ;
    -- Griffiths (2002), s.v. noǥojegi: sg noGojegi, pl noGojedi.
    Fish = kbcFreeMasc "noGojegi" "noGojedi" ;
    -- Griffiths (2002), s.v. weenigi: plural weenaGa.
    Food = kbcBoundMasc "weenigi" "weenaGa" ;
    -- Griffiths (2002): liwenigi liwenadi liwenaǥa masc. n.
    Intestine = kbcBoundMasc "wenigi" "wenadi" ;
    Gift = kbcBoundMasc "boonigi" "boonaGa" ;
    -- Griffiths (2002), s.v. nelokodi: plural nelokododipi.
    Grandfather = kbcBoundMasc "nelokodi" "nelokododipi" ;
    -- Griffiths' bound root acilo is vowel-initial. The automatic paradigm
    -- selects y- before this stem and uses the explicit plural acilodi.
    Grave = kbcFreeMasc "apiigo" "apiigotedi" ;
    Habit = kbcBoundMasc "akatigi" "akataGa" ;
    Head = kbcBoundMasc "acilo" "acilodi" ;
    Heart = kbcBoundFem "aaleGena" "aaleGenali" ;
    Hog_Plum = kbcMissingNoun ;
    -- The automatic paradigm selects l- before this vowel-initial root; the
    -- plural form still needs a verified lemma-level entry.
    Hook = kbcBoundFem "omiigo" "omiigoli" ;
    House = kbcBoundMasc "iGeladi" "iGelatedi" ;
    Hunt = kbcBoundMasc "awikajegi" "awikajetedi" ;
    Suffering = kbcBoundMasc "awikodigi" "awikodico" ;
    Husband = kbcBoundMasc "odawa" "odawadi" ;
    Joanna = properNameKbc "Joana" ;
    Knife = kbcBoundMasc "odaajo" "odaajoli" ;
    -- ioladi iolatedi (Griffiths 2002)
    Language = kbcFreeMasc "ioladi" "iolatedi" ;
    Life = kbcMissingNoun ;
    Man = kbcFreeMasc "Goneleegiwa" "Goneleegiwadi" ;
    Maria = properNameKbc "Maria" ;
    -- UD lemma otiidi; lotiidi is attested as Number=Plur and Person[psor]=3.
    -- This plurale tantum has no unpossessed or singular form. Gender is
    -- unknown because agreement is neutralized in the plural.
    -- The automatic onset selector recognizes the vowel-initial plural stem
    -- (Griffiths 2002:337).
    Milk = kbcNounPluralOnly KbcBound "otiidi" ;
    Name = kbcBoundMasc "boonaGadi" "boonaGatedi" ;
    Need = kbcBoundMasc "aGalanigi" "aGalanaGa" ;
    Nest = kbcMissingNoun ;
    News = kbcBoundMasc "bodigi" "bodicetedi" ;
    Night = kbcMissingNoun ;
    Oil = kbcMissingNoun ;
    Palm = kbcMissingNoun ;
    -- Griffiths (2002), s.v. naigi: plural naicoli.
    Path = kbcFreeMasc "naigi" "naicoli" ;
    Pedro = properNameKbc "Pedilo" ;
    -- Griffiths (2002:85) gives iwigo/iwicidi; niwigo/niwicidi are not
    -- entered here because the n-/ni- series is deferred. The I-initial
    -- paradigm generates iwigo, liwigo, and Godiwigo from these forms.
    Picture = kbcBoundMasc "iwigo" "iwicidi" ;
    Pit = kbcMissingNoun ;
    Pot = kbcFreeFem "boote" "bootitedi" ;
    Pumpkin = kbcMissingNoun ;
    -- A free noun: bare weiigi occurs as an NP in the UD treebank. Griffiths
    -- (2002:338), Quadro 2, gives the general free-noun prefixes: ini-/Gani-/
    -- ni-/Goni- before consonants and in-/Gan-/n-/Gon- before vowels.
    -- The source TBP JSON segments surface niweiigi as n + weiigi and glosses
    -- the prefix Ant; morphophonology supplies i before the root-initial w.
    -- The plural possessed base remains explicit; verify its forms from a
    -- source or speaker data.
    Lake = kbcFreeMasc "weiigi" "weiicitedi" ;
    River = kbcFreeMasc "akiidi" "akiititedi" ;
    Shelf = kbcBoundFem "anodaGalate" "anodaGaladi" ;
    Seasoned_Food = kbcBoundMasc "biogo" "biko" ;
    Seed = kbcMissingNoun ;
    -- Griffiths (2002): beneela,plural beneelatedi. No 3rd-person possessive forms is provided.
    Sieve = kbcFreeFem "beneela" "beneelatedi" ;
    Story = kbcBoundMasc "atematigo" "atematiko" ;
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
    Service = kbcBoundMasc "oenatagi" "oenataka" ;
    Stone = kbcFreeFem "wetiGa" "wetiadi"  ;
    -- niladigodi niladigotiidi subst masc rua dele
    -- só na cidade
    -- ladigodi rua da cidade
    Street = kbcFreeMasc "ladigodi" "ladigotiidi" ;
    Tapioca_Cake = kbcNoun KbcOptional "biju" "bejoli" "TODO_CAKE_P1" "TODO_CAKE_P3" "TODO_CAKE_P1_PL" "TODO_CAKE_P3_PL" ;
    Tent = kbcFreeFem "balaacogo" "balaacogoli";
    -- Griffiths (2002), s.v. ǥatodi: plural Gatotitedi.
    Toucan = kbcFreeMasc "Gatodi" "Gatotitedi" ;
    -- Griffiths (2002), s.v. niale: plural nialeli.
    Tree = kbcFreeFem "niale" "nialeli" ;
    Walking_Stick = kbcBoundMasc "giilaGadi" "giilaGadi" ; -- PL not listed in Griffiths (2002)
    Wave = kbcFreeMasc "ebeeGa" "ebekadi" ;
    Water = kbcMissingNoun ;
    Water_Pot = kbcBoundFem "eo" "eoli" ;
    Weakness = kbcBoundMasc "aGamalaGa" "aGamaleGeco" ;
    -- The XFST distinguishes homophonous roots by sense and gender.
    Wife = kbcBoundFem "odawa" "odawadi" ;
    Woman = kbcFreeFem "iwaalo" "iwaalepodi" ;
    Wonder = kbcBoundMasc "biniigi" "binico" ;
    Word = kbcBoundMasc "otaGa" "otaka" ;
    Work = kbcBoundMasc "bakedi" "baketedi" ;
    Work_Place = kbcBoundMasc "bakadi" "bakatedi" ;
}
