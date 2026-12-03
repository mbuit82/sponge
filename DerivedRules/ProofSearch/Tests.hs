module DerivedRules.ProofSearch.Tests where

import Core
import Defs.Specs
import Defs.Operators
import DerivedRules.UseDerivedRules
import DerivedRules.ProofSearch.Sequents
import Parse.Sentences
import DerivedRules.ProofSearch.G4Compiler
import DerivedRules.ProofSearch.Sequents
import DerivedRules.Utils

import Data.Maybe
import qualified Data.Set as Set

g4StrPS :: G4Logic -> String -> SequentProof
g4StrPS g4Logic = (g4ProofSearch g4Logic) . parseSequent

g4ThmStrPS :: G4Logic -> String -> SequentProof
g4ThmStrPS g4Logic str = g4StrPS g4Logic ("=> " ++ str)

-- c and t are for seeing things for testing
t :: String -> SequentProof
t = g4ThmStrPS g4ip

c :: SequentProof -> IO ()
c seqpf = mapM_ print (proofTreeToLines (compileG4 seqpf))

ts :: String -> SequentProof
ts = g4ProofSearch g4ip . parseSequent

cts :: String -> IO ()
cts = c . ts


-- andLCase x eqPf@(ProofTree eqpfc _ eqspfs) =
--     let subst = ("X", x) : getSubstWithFail (parse [] [bicond] "A <> B") eqpfc in
--     let p = \str -> parseWithSubst [cond, andOp, orOp, negOp, box] [diamond, bicond] str subst in
--     let asPf = fromJust (axProofSearch g4ip (parseSequent "A <> B => (X & A) <> (X & B)")) in
--     composeDerivations (mkSentSubsts eqspfs) asPf

-- andRCase x eqPf@(ProofTree eqpfc _ eqspfs) =
--     let subst = ("X", x) : getSubstWithFail (parse [] [bicond] "A <> B") eqpfc in
--     let p = \str -> parseWithSubst [cond, andOp, orOp, negOp, box] [diamond, bicond] str subst in
--     let asPf = fromJust (axProofSearch g4ip (parseSequent "A <> B => (A & X) <> (B & X)")) in
--     composeDerivations (mkSentSubsts eqspfs) asPf


-- -- not quite it either
-- genCase :: ProofTree -> ProofTree
-- genCase pft@(ProofTree pfc _ sEqPfs) =
--     let seq = Sequent (Set.fromList (map pfContent sEqPfs)) (Set.singleton pfc) in
--     let asPf = case axProofSearch g4ip seq of
--                 Nothing -> error "equivalence proof failed"
--                 Just pf -> pf in
--     composeDerivations (mkSentSubsts sEqPfs) asPf
--     -- let subst = concatMap (getSubstWithFail (parse [] [bicond] "A1 <> A2") . pfContent) subEqPfs in
    
    -- -- let substL = getSubstWithFail (parse [] [bicond] "A1 <> A2") (pfContent eqLPf) in
    -- -- let substR = getSubstWithFail (parse [] [bicond] "B1 <> B2") (pfContent eqRPf) in
    -- let subst = substL ++ substR in
    -- -- let p = \str -> parseWithSubst [cond, andOp, orOp, negOp, box] [diamond, bicond] str subst in
    -- let schemaSeq = parseSequent (rOp binOpSymbol "A1 <> A2, B1 <> B2 => (A1 * B1) <> (A2 * B2)") in
    -- let seq = instantiateSequent Set.empty subst seq in
    -- let asPf = case axProofSearch g4ip seq of
    --             Nothing -> error "equivalence proof failed"
    --             Just pf -> pf in
    -- composeDerivations (mkSentSubsts [eqLPf, eqRPf]) asPf

rOp :: String -> String -> String
rOp binOpSymbol [] = []
rOp binOpSymbol (x:xs) =
    case x of
        '*' -> binOpSymbol ++ (rOp binOpSymbol xs)
        _ -> x : (rOp binOpSymbol xs)

binGenCase :: String -> ProofTree -> ProofTree -> ProofTree
binGenCase binOpSymbol eqLPf eqRPf =
    let substL = getSubstWithFail (parse [] [bicond] "A1 <> A2") (pfContent eqLPf) in
    let substR = getSubstWithFail (parse [] [bicond] "B1 <> B2") (pfContent eqRPf) in
    let subst = substL ++ substR in
    -- let p = \str -> parseWithSubst [cond, andOp, orOp, negOp, box] [diamond, bicond] str subst in
    let schemaSeq = parseSequent (rOp binOpSymbol "A1 <> A2, B1 <> B2 => (A1 * B1) <> (A2 * B2)") in
    let seq = instantiateSequent Set.empty subst seq in
    let asPf = case axProofSearch g4ip seq of
                Nothing -> error "equivalence proof failed"
                Just pf -> pf in
    composeDerivations (mkSentSubsts [eqLPf, eqRPf]) asPf

andGenCase :: ProofTree -> ProofTree -> ProofTree
andGenCase = binGenCase "&"
    
    -- let asPf = fromJust (axProofSearch g4ip (parseSequent "A <> B => (A & X) <> (B &)")) in


lazyIndCase :: Substitution -> String -> ProofTree -> ProofTree
lazyIndCase subst indCaseStr eqPf@(ProofTree eqpfc _ eqspfs) = 
    let p = \str -> parseWithSubst [cond, andOp, orOp, negOp, box] [diamond, bicond] str subst in
    let asPf = fromJust (axProofSearch g4ip (parseSequent ("A <> B => " ++ indCaseStr))) in
    composeDerivations (mkSentSubsts eqspfs) asPf

lazyBinOpCase :: String -> Sentence -> ProofTree -> ProofTree
lazyBinOpCase indCaseStr x eqPf@(ProofTree eqpfc _ eqspfs) =
    let subst = ("X", x) : getSubstWithFail (parse [] [bicond] "A <> B") eqpfc in
    lazyIndCase subst indCaseStr eqPf

negCase :: ProofTree -> ProofTree
negCase eqPf@(ProofTree eqpfc _ _) = 
    lazyIndCase (getSubstWithFail (parse [] [bicond] "A <> B") eqpfc) "~A <> ~B" eqPf

-- sameTopOp :: Sentence -> Sentence -> Maybe String
-- sameTopOp (OpNode op1 [OpNode op1' [OpNode op1'' arg]]) (OpNode op2 [OpNode op2' [OpNode op2'' arg]])
--     | op1 == op2 && op1 == negOp && op1' == op2' && op1' == box && op1'' == op2'' && op1'' == negOp =
--         Just "Diamond"
--     | op1 == op2 = (Just (operatorName op1))
--     | otherwise = Nothing
-- sameTopOp (Atom a) (Atom b) = Nothing
-- sameTopOp (Atom a) (OpNode op2 args2) = Nothing
-- sameTopOp (OpNode op1 args1) (Atom b) = Nothing
-- sameTopOp (OpNode op1 args1) (OpNode op2 args2) =
--     if op1 == op2 then (Just (operatorName op1)) else Nothing

-- theThing :: Sentence -> Sentence -> ProofTree 
-- theThing oldSent newSent 
--     | oldSent == newSent = undefined
--     | otherwise = case sameTopOp oldSent newSent of
--         Nothing -> undefined -- these two sentences are presumably equivalent
--         Just "Conditional" -> undefined
--         Just "And" -> undefined
--         Just "Or" -> undefined
--         Just "Not" -> undefined
--         Just "Box" -> undefined
--         Just "Diamond"


-- topLevelMatch :: Sentence -> Sentence -> Bool
-- topLevelMatch oldSent newSent 
--     | oldSent == newSent = True
--     | otherwise =
--         case oldSent of
--             Atom a -> error "IDK"
--             OpNode op args -> case 



-- substEqs :: Sentence -> Sentence -> ProofTree
-- substEqs oldSent newSent 


andLCase :: Sentence -> ProofTree -> ProofTree
andLCase = lazyBinOpCase "(X & A) <> (X & B)"
andRCase :: Sentence -> ProofTree -> ProofTree
andRCase = lazyBinOpCase "(A & X) <> (B & X)"
orLCase :: Sentence -> ProofTree -> ProofTree
orLCase = lazyBinOpCase "(X v A) <> (X v B)"
orRCase :: Sentence -> ProofTree -> ProofTree
orRCase = lazyBinOpCase "(A v X) <> (B v X)"
condLCase :: Sentence -> ProofTree -> ProofTree
condLCase = lazyBinOpCase "(X -> A) <> (X -> B)"
condRCase :: Sentence -> ProofTree -> ProofTree
condRCase = lazyBinOpCase "(A -> X) <> (B -> X)"
-- negCase :: ProofTree -> ProofTree
-- negCase = 




g4Test :: G4Logic -> String -> Bool
g4Test g4Logic = checkSeqProof . (g4ThmStrPS g4Logic)

-- depends on checkProof which I think was faulty
testG4AndCompiler :: String -> IO Bool
testG4AndCompiler str = do
    let compiledProof = cProofSearch (ProofTree (parse [andOp, orOp, negOp, cond] [] str) "DUMMY" [])
    unfolded <- useEverythingButDeduction "classical" compiledProof 
    pure (checkProof (getLogic "classical") unfolded)

ruleInProof :: SequentRule -> SequentProof -> Bool 
ruleInProof seqrl seqpf@(SequentProof seqpfc seqpfj subseqpfs) =
    if seqrl == seqpfj 
        then True
        else case subseqpfs of
            Nothing -> False
            Just s -> or (map (ruleInProof seqrl) s)

getRulesInProof :: SequentProof -> Set.Set SequentRule
getRulesInProof seqpf@(SequentProof _ seqpfj subseqpfs) =
    case subseqpfs of
        Nothing -> Set.singleton seqpfj
        Just s -> Set.union (Set.singleton seqpfj) (Set.unions (map getRulesInProof s))

condTests :: [String]
condTests = [
    "A -> A", -- identity
    "A -> (B -> A)", -- Simp
    "(A -> (B -> C)) -> ((A -> B) -> (A -> C))", -- Frege
    "A -> ((A -> B) -> B)", -- modus ponens (assertion)
    "(A -> B) -> ((B -> C) -> (A -> C))", -- suffixing (hyp syll)
    "(B -> C) -> ((A -> B) -> (A -> C))", -- prefixing (transitivity)
    "(A -> B) -> ((P -> (B -> C)) -> (P -> (A -> C)))", -- both suffixing and prefixing
    "(A -> (B -> C)) -> (B -> (A -> C))" -- switch args
    ]

andTests :: [String]
andTests = [
    "A -> (B -> (A & B))", -- And Intro
    "(A & B) -> A", -- And Elim L
    "(A & B) -> B", -- And Elim R
    "(A & B) -> (B & A)", -- and comm
    "(A & (B & C)) -> ((A & B) & C)", -- and assoc 1
    "((A & B) & C) -> (A & (B & C))", -- and assoc 2
    "((A & B) -> C) -> (A -> (B -> C))", -- currying
    "(A -> (B -> C)) -> ((A & B) -> C)", -- uncurrying
    "(((D -> G) & B) -> C) -> ((D -> G) -> (B -> C))" -- L->4 test
    ]

orTests :: [String]
orTests = [
    "A -> (A v B)", -- Or Intro L
    "B -> (A v B)", -- Or Intro L
    "(A -> C) -> ((B -> C) -> ((A v B) -> C))", -- Or Elim
    "(A v B) -> (B v A)", -- or comm
    "(A v (B v C)) -> ((A v B) v C)", -- or assoc 1
    "((A v B) v C) -> (A v (B v C))", -- or assoc 2
    "((A v B) -> C) -> ((A -> C) & (B -> C))", -- idk what it's called
    "((A v B) -> C) -> ((D -> (A v B)) -> (D -> C))",
    "((A -> C) & (B -> C)) -> ((A v B) -> C)", -- reverse of abovs
    "((A -> A) -> (B v C)) -> (B v C)", -- test Rv embedded in L->->
    "(A & (B v C)) -> ((A & B) v (A & C))", -- dist and over or
    "(A v (B & C)) -> ((A v B) & (A v C))", -- dist or over and
    "((A & B) -> (C1 v C2)) -> (A -> (B -> (C1 v C2)))" -- currying  modified
    ]

modalTests :: [String]
modalTests = [
    "LA -> LA",
    "((LA & (LA -> (LB v LC))) -> (LB v LC))"
    ]

negTests :: [String]
negTests = [
    "~(A & ~A)", -- lnc
    "(A -> B) -> (~B -> ~A)", -- contraposition
    "A -> ~~A", -- dni
    "(A -> ~B) -> (B -> ~A)", -- wiki neg axiom
    "(A -> ~A) -> ~A", -- reductio (Hackstaff)
    "~A -> (A -> B)", -- neg elim
    "(A -> B) -> ((A -> ~B) -> ~A)", -- neg intro
    -- the proof generated for this is actually a proof of Hackstaff |- Neg Intro! 
    "~A -> ((A v B) -> B)", -- disjunctive syllogism
    "(A -> B) -> (~~A -> ~~B)", -- double contraposition (600 lines)
    "(~A v B) -> (A -> B)", -- or implies arrow
    "~(A v B) -> (~A & ~B)", -- DM
    "(~A & ~B) -> ~(A v B)", -- DM
    "(~A v ~B) -> ~(A & B)", -- DM
    "(C & ~D) -> ~(C -> D)",
    "~(C -> D) -> ~~(C & ~D)",
    "~(C -> D) -> ~~C",
    "((~C -> B) & ~B) -> ~~C",
    "~~((~C -> B) -> (C v B))",
    "((~C -> B) & ~~~B) -> ~~C",
    "((~A -> B) & ~~~A) -> B",
    "~~~A -> ~A", -- TNE
    "~A -> ~~~A", -- TNI
    "~~~~A -> ~~A", -- QNE
    "~~A -> ~~~~A" -- QNI
    ]


classicalTests :: [String] -- should fail for G4mp and G4ip
classicalTests = [
    "((A -> B) -> A) -> A", -- peirce
    "A v ~A", -- lem
    "~~A -> A", -- dne
    "(A -> B) -> (~A v B)", -- arrow implies or
    "(~B -> ~A) -> (A -> B)", -- backward contraposition (700 lines)
    "~(A & B) -> (~A v ~B)", -- demorgans classical case
    "~(~A & ~B) -> (A v B)", -- SF version of DM
    "(~A -> A) -> A" -- consequentia mirabilis
    ]

doubleNegTests :: [String] -- should pass for G4ip
doubleNegTests = map (\s -> "~~(" ++ s ++ ")") classicalTests