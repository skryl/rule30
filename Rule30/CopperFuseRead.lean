import Rule30.CopperFuseBoard

/-! One shared physical site pair agrees with the two leading symbols
of the complete generated-tape parse. The earlier mark and each intervening
copy are also present on the ordinary moving rows. -/
namespace Rule30.Copper.Fuse
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Flag (program cfg mark carries detected cell blank emit pad boot lead carrier data rep)
open Duo (active negative)
open Loop (Setup)
open Flag (rank span header roof pin west entry lag pos offset medium)
open Queue.Tower.Sentry.Canal
open Flag (detector tested Match captured)
open Queue.Binary (parse Move)
open Flag (Reads Contains shape decoded)
set_option maxRecDepth 4096
variable (n : Nat) (a b : Bool)

theorem advance (i : Nat) (l : live program (input n a b) (i+1)) :
    let c := sender n a b
    let t := strobe n a b i
    let s := current n a b i
    Queue.Binary.State c s t ∧ parse c 18 (c.row t) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Move c shape (c.row t) d ↔ d=k) ∧
      t+k=strobe n a b (i+1) ∧ Queue.Binary.State c (CTS.next s) (t+k) := by
  have z := Queue.Binary.move (literalTable n a b) rfl l
  rw [show (Queue.Fast.raw program).length=18 by decide,
    show Queue.Fast.shape program=shape by decide] at z
  exact z

theorem joint :
    let c := sender n a b
    let y := c.row (epoch n b)
    Queue.Binary.State c (current n a b (count n)) (epoch n b) ∧
    parse c 18 y (count n) (payload n a b)=true ∧
    (∃v,parse c 18 y (count n) (a::b::v)=true) ∧
    (Contains c y ↔ active a b) := by
  have h := advance n a b _ (lives n a b (count n) (Or.inr (Nat.le_refl _)))
  dsimp only at h ⊢
  rw [common] at h
  have y := h.2.1
  rw [generated] at y
  obtain ⟨v,g⟩ := generatedPair n a b
  exact ⟨h.1,y,⟨v,by rw [←g];exact y⟩,(decoded h.1).2.symm.trans (marked _ _ _)⟩

theorem when (h : active a b) :
    let c := sender n a b
    let j := if b then stage n+3 else 63
    j<count n ∧ Contains c (c.row (strobe n a b j)) ∧
    ∀i<j, ¬Contains c (c.row (strobe n a b i)) := by
  let j := if b then stage n+3 else 63
  have p : j<count n := by unfold j count pass stage;split <;> omega
  have r : detected (current n a b j) ∧ ∀i<j, ¬detected (current n a b i) := by
    unfold j
    cases b
    · exact newLeft _ _
    cases a
    · exact newRight _
    contradiction
  have z := advance n a b _ (lives _ _ _ _ (Or.inr (Nat.le_of_lt p)))
  refine ⟨p,(decoded z.1).2.mp r.1,?_⟩
  intro i l t
  have y := advance n a b i (lives _ _ _ _ (Or.inr (Nat.le_of_lt (Nat.lt_trans l p))))
  exact r.2 _ l ((decoded y.1).2.mpr t)

theorem silentAll (i : Nat) :
    let c := sender n true true
    ¬Contains c (c.row (strobe n true true i)) := by
  have h := advance n true true i (lives n true true _ (Or.inl (by simp [active])))
  exact fun g => (continuing n i).2 ((decoded h.1).2.mpr g)

theorem everyCopy (j : Nat) (l : j<n) :
    let i := stage n+18+7*j+6
    let c := sender n false b
    let v := data (n-(j+1))++record false b++data j
    let t := strobe n false b i
    parse c 18 (c.row t) i (true::v)=true ∧
    (∀d,Move c shape (c.row t) d ↔ d=Queue.Binary.cost program i true v) ∧
    t+Queue.Binary.cost program i true v=strobe n false b (i+1) ∧
    parse c 18 (c.row (strobe n false b (i+1))) (i+1) (v++cell)=true := by
  let i := stage n+18+7*j+6
  let v := data (n-(j+1))++record false b++data j
  obtain ⟨l₂,g,f⟩ := repeated n b j l
  obtain ⟨_,u,k,_,mv,d,_⟩ := advance n false b i
    (lives _ _ _ _ (Or.inr (Nat.le_of_lt l₂)))
  have y := (advance n false b (i+1) (lives _ _ _ _ (Or.inr l₂))).2.1
  change current n false b i=_ at g
  change current n false b (i+1)=_ at f
  rw [g] at u
  rw [f] at y
  have h : Move (sender n false b) shape ((sender n false b).row (strobe n false b i))
      (Queue.Binary.cost program i true v) := by
    refine ⟨i,true,v,u,?_⟩
    rw [←show Queue.Fast.shape program=shape by decide]
    exact (Queue.Binary.duration _ (literalTable n false b) ..).symm
  have e := (mv _).mp h
  rw [←e] at d mv
  exact ⟨u,mv,d,y⟩

end Rule30.Copper.Fuse
