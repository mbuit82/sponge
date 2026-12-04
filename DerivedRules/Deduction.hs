module DerivedRules.Deduction where

import Core
import Parse.Sentences

import Defs.Operators
import Defs.Rules

import DerivedRules.Utils

import qualified Data.Map as Map
import Data.Maybe
import Control.Applicative ((<|>))

hypCaseDerivedRule :: ProofTree -> ProofTree
hypCaseDerivedRule (ProofTree h _ _) =
    ProofTree (p "H -> H") "Modus Ponens" 
        [ProofTree (p "H -> (H -> H)") "Simp" [],
        ProofTree (p "(H -> (H -> H)) -> (H -> H))") "Modus Ponens" 
            [ProofTree (p "H -> ((H -> H) -> H)") "Simp" [],
            ProofTree (p "((H -> ((H -> H) -> H)) -> ((H -> (H -> H)) -> (H -> H)))") "Frege" []]]
    where 
        p = \str -> parseWithSubst [cond] [] str [("H", h)]

axiomCaseDerivedRule :: Sentence -> ProofTree -> ProofTree
axiomCaseDerivedRule hyp pft@(ProofTree pfc pfj _) =
    ProofTree (p "H -> C") "Modus Ponens" 
        [pft,
        ProofTree (p "C -> (H -> C)") "Simp" []]
    where 
        p = \str -> parseWithSubst [cond] [] str [("H", hyp), ("C", pfc)]



unify :: [Sentence] -> [Sentence] -> Maybe Substitution
unify schemas currs = foldl' sumIfCoherent' (Just []) (zipWith getSubst schemas currs)

hypSyll :: ([Sentence], Sentence)
hypSyll = ([parse [cond] [] "H -> P", parse [cond] [] "P -> Q"], (parse [cond] [] "H -> Q"))

middleP :: ([Sentence], Sentence)
middleP = ([parse [cond] [] "P", parse [cond] [] "H -> (P -> Q)"], (parse [cond] [] "H -> Q"))

recMP :: ([Sentence], Sentence)
recMP = ([parse [cond] [] "H -> P", parse [cond] [] "H -> (P -> Q)"], (parse [cond] [] "H -> Q"))
    

modusPonensCaseDerivedRule :: ProofTree -> Maybe ProofTree
modusPonensCaseDerivedRule (ProofTree pfc pfj spfs@[hpPf, hpqPf]) = 
    case unify (fst recMP) (map pfContent spfs) of
        Nothing -> Nothing
        Just subst -> 
            let p = \str -> parseWithSubst [cond] [] str subst in
            Just (ProofTree (p "H -> Q") "Modus Ponens"
                    [hpPf,
                    ProofTree (p "(H -> P) -> (H -> Q)") "Modus Ponens" 
                            [hpqPf,
                            ProofTree (p "(H -> (P -> Q)) -> ((H -> P) -> (H -> Q))") "Frege" []]])

hypSyllCaseDerivedRule :: ProofTree -> Maybe ProofTree
hypSyllCaseDerivedRule (ProofTree pfc pfj spfs@[hpPf, pqPf]) = 
    case unify (fst hypSyll) (map pfContent spfs) of
        Nothing -> Nothing
        Just subst -> 
            let p = \str -> parseWithSubst [cond] [] str subst in
            Just (ProofTree (p "H -> Q") "Modus Ponens"
                    [hpPf,
                    ProofTree (p "(H -> P) -> (H -> Q)") "Modus Ponens" 
                        [ProofTree (p "H -> (P -> Q)") "Modus Ponens" 
                            [pqPf,
                            ProofTree (p "(P -> Q) -> (H -> (P -> Q))") "Simp" []],
                        ProofTree (p "(H -> (P -> Q)) -> ((H -> P) -> (H -> Q))") "Frege" []]])
    -- where
    --     subst = fromJust (unify (fst hypSyll) (map pfContent spfs))
    --     p = \str -> parseWithSubst [cond] [] str subst
    --     [hpPf, pqPf] = spfs

middlePCaseDerivedRule :: ProofTree -> Maybe ProofTree
middlePCaseDerivedRule (ProofTree pfc pfj spfs@[pPf, hpqPf]) = 
    case unify (fst middleP) (map pfContent spfs) of
        Nothing -> Nothing
        Just subst -> 
            let p = \str -> parseWithSubst [cond] [] str subst in
            Just (ProofTree (p "H -> Q") "Modus Ponens"
                    [ProofTree (p "H -> P") "Modus Ponens"
                        [pPf,
                        ProofTree (p "P -> (H -> P)") "Simp" []],
                    ProofTree (p "(H -> P) -> (H -> Q)") "Modus Ponens" 
                        [hpqPf,
                        ProofTree (p "(H -> (P -> Q)) -> ((H -> P) -> (H -> Q))") "Frege" []]])

proofIsClosed :: ProofTree -> Bool
proofIsClosed pft@(ProofTree _ pfj spfs) =
    case pfj of
        "Assumption" -> True
        _ -> and (map proofIsClosed spfs)

-- OLD deduction
oldUseDeduction' :: Sentence -> ProofTree -> ProofTree
oldUseDeduction' hyp pfTree@(ProofTree pfc pfj spfs) =
    case pfj of
        "Modus Ponens" -> fromJust (modusPonensCaseDerivedRule pfTree) -- NOTE the change
        "Assumption" -> if pfContent pfTree == hyp
                            then hypCaseDerivedRule pfTree
                            else axiomCaseDerivedRule hyp pfTree
        -- "Necessitation" -> error ("deduction a necessitated sentence: " ++ show hyp ++ show pfTree)
        _ -> axiomCaseDerivedRule hyp pfTree

-- deduction should be the last transformation that happens
useDeduction' :: Sentence -> ProofTree -> ProofTree
useDeduction' hyp pfTree@(ProofTree pfc pfj spfs) =
    case pfj of
        "Modus Ponens" -> 
            let currPrems = map pfContent spfs in
            case unify (premises modusPonens) currPrems of
                Just s -> pfTree
                -- the order of the unifications below matters. 
                -- specifically, for convergence_axiom for S4.4 (though the issue is completely independent of the modal aspect)
                Nothing -> 
                    let msg = "something wrong in new deduction fock" ++ "\n" ++
                                show hyp ++ "\n" ++ 
                                show pfc ++ "\n" ++ 
                                show pfj ++ "\n" ++ 
                                show (map (\pft -> (pfContent pft, pfJustification pft)) spfs) in
                    fromMaybe (error msg)
                    (modusPonensCaseDerivedRule pfTree <|>
                    hypSyllCaseDerivedRule pfTree <|> 
                    middlePCaseDerivedRule pfTree)
        "Assumption" -> if pfContent pfTree == hyp
                            then hypCaseDerivedRule pfTree
                            else pfTree
        "Necessitation" -> if proofIsClosed pfTree
                            then pfTree
                            else error "bad case"
        _ -> pfTree

useDeduction :: Sentence -> ProofTree -> ProofTree
useDeduction hyp = applyOverTree (useDeduction' hyp)

eliminateObjectDeduction' :: ProofTree -> ProofTree
eliminateObjectDeduction' (ProofTree pfc "Deduction Lemma" [spf]) =
    let [dArg] = getNEmbeddedAntecedents cond 1 pfc in
    let deducted = (useDeduction dArg spf) in
    if deducted == spf -- happens if you never use the assumption
        -- only happens in compiler, contrapositive backwards
        then axiomCaseDerivedRule dArg deducted
        else deducted
eliminateObjectDeduction' (ProofTree pfc "Deduction Lemma" spfs) =
    error ("deduction should have one arg but has two: " ++ show spfs)
eliminateObjectDeduction' pft = pft

eliminateObjectDeduction :: ProofTree -> ProofTree
eliminateObjectDeduction = applyOverTree eliminateObjectDeduction'

normalize' :: ProofTree -> ProofTree
normalize' pft@(ProofTree q "Modus Ponens" [pPf, ProofTree pq "Deduction Lemma" [spf]]) =
    composeDerivations (mkSentSubsts [pPf]) spf
normalize' pft = pft

-- inefficient
-- potentially endlessly looping
-- but I'm like 99% sure strong normalization holds for the system I'm working in
-- since it's basically a stripped down version of ND
-- so endless looping does not happen
normalize :: ProofTree -> ProofTree
normalize pft =
    let normed = applyOverTree normalize' pft in
    if pft == normed then pft else normalize normed