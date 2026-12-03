module DerivedRules.ProofSearch.EqSubst where

import Core
import Parse.Sentences
import Defs.Operators

import DerivedRules.Utils
import DerivedRules.ProofSearch.Sequents
import DerivedRules.ProofSearch.G4Compiler

import Data.Maybe
import qualified Data.Map as Map
import qualified Data.Set as Set

sameTopOp :: Sentence -> Sentence -> Maybe (String, [[Sentence]])
sameTopOp (OpNode op1 [OpNode op1' [OpNode op1'' arg1]]) (OpNode op2 [OpNode op2' [OpNode op2'' arg2]])
    | op1 == op2 && op1 == negOp && op1' == op2' && op1' == box && op1'' == op2'' && op1'' == negOp =
        Just ("Diamond", [arg1, arg2])
    | op1 == op2 = (Just (operatorName op1, [[OpNode op1' [OpNode op1'' arg1]], [OpNode op2' [OpNode op2'' arg2]]]))
    | otherwise = Nothing
sameTopOp (OpNode op1 args1) (OpNode op2 args2) =
    if op1 == op2 then (Just (operatorName op1, [args1, args2])) else Nothing
sameTopOp _ _ = Nothing

modalCase :: String -> ProofTree -> ProofTree
modalCase modalOpName eqPf@(ProofTree eqpfc _ _) = 
    let subst = getSubstWithFail (parse [cond] [] "A -> B") eqpfc in
    let p = \str -> parseWithSubst [cond, andOp, orOp, negOp, box] [diamond, bicond] str subst in
    case modalOpName of
        "Diamond" -> ProofTree (p "MA -> MB") "K reasoning" [eqPf]
        "Box" -> ProofTree (p "LA -> LB") "K reasoning" [eqPf]
        _ -> error "unrecognized modal operator"

getSubstPf :: [(Sentence, ProofTree)] -> Sentence -> Sentence -> ProofTree
getSubstPf sentSubsts oldSent newSent
    | oldSent == newSent = axProofSearchWithFail g4ip (Sequent Set.empty (Set.singleton (OpNode cond [oldSent, newSent])))
    | otherwise = case Map.lookup (OpNode cond [oldSent, newSent]) (Map.fromList sentSubsts) of
        Just pf -> pf
        Nothing -> case sameTopOp oldSent newSent of
            Nothing -> axProofSearchWithFail g4ip (Sequent Set.empty (Set.singleton (OpNode cond [oldSent, newSent])))
            Just ("Box", [[oldArg], [newArg]]) -> modalCase "Box" (getSubstPf sentSubsts oldArg newArg)
            Just ("Diamond", [[oldArg], [newArg]]) -> modalCase "Diamond" (getSubstPf sentSubsts oldArg newArg)
            Just ("Conditional", [[oldAnt, oldConsq], [newAnt, newConsq]]) -> 
                let antPfs = map (\(s1, s2) -> getSubstPf sentSubsts s1 s2) [(newAnt, oldAnt), (oldConsq, newConsq)] in
                let ant = Set.fromList (map pfContent antPfs) in
                let asPf = axProofSearchWithFail g4ip (Sequent ant (Set.singleton (OpNode cond [oldSent, newSent]))) in
                composeDerivations (mkSentSubsts antPfs) asPf
            Just (_, [oldArgs, newArgs]) -> 
                let antPfs = zipWith (getSubstPf sentSubsts) oldArgs newArgs in
                let ant = Set.fromList (map pfContent antPfs) in
                let asPf = axProofSearchWithFail g4ip (Sequent ant (Set.singleton (bicondDef [oldSent, newSent]))) in
                composeDerivations (mkSentSubsts antPfs) asPf

solveSubst :: Sentence -> ProofTree -> [(Sentence, ProofTree)] -> ProofTree
solveSubst newSent pfOld sentSubsts = 
    let eqPf = getSubstPf sentSubsts (pfContent pfOld) newSent in
    let subst = getSubstWithFail (parse [cond] [] "OLD -> NEW") (pfContent eqPf) in
    let p = \str -> parseWithSubst [cond, andOp, orOp, negOp, box] [diamond, bicond] str subst in
    ProofTree (p "NEW") "Modus Ponens" [pfOld, eqPf] 

useSubst' :: ProofTree -> ProofTree
useSubst' (ProofTree newSent "Substitution" (pfOld:implPfs)) =
    solveSubst newSent pfOld (mkSentSubsts implPfs)
useSubst' pft = pft

useSubst :: ProofTree -> ProofTree
useSubst = applyOverTree useSubst'