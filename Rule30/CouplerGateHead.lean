import Rule30.CouplerGateWindow

/-! Relate the packet grammar to ordinary one-command-at-a-time
head reads. Earlier writes can change the tail, never these bits. -/
namespace Rule30.Coupler.Gate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine letter middle record clock)
open Track (machine)
open Return (table prog begin atStep)
set_option maxHeartbeats 450000
set_option maxRecDepth 7400
set_option Elab.async false

def high (P u : Word) (i : Nat) := (atStep P u i).head?=some true
def hit (P u : Word) (i : Nat) := high P u i ∨ high P u (i+1)

theorem read {p : CTS.Program} (s : CTS.Config p) (i : Nat) (l : i<s.tape.length) :
    (iterateSource CTS.next s i).tape.head?=s.tape[i]? := by
  induction i generalizing s with
  | zero =>
    rw [iterateSource]
    cases s.tape <;> rfl
  | succ i ih =>
    obtain ⟨z,w⟩ := s
    change i+1<w.length at l
    cases w with
    | nil => contradiction
    | cons b w =>
      rw [List.length_cons] at l
      rw [iterateSource,CTS.next]
      dsimp only
      cases b
      · exact ih _ (by dsimp;omega)
      rw [ih _ (by dsimp;rw [List.length_append];omega)]
      exact List.getElem?_append_left (by omega)

theorem raw (P : Word) (s : Weave.State) (i : Nat) (l : i<(chunk P s).length) :
    (iterateSource CTS.next (Weave.start (table P) s) i).tape.head?=(chunk P s)[i]? := by
  rw [chunk,List.length_append] at l
  rw [chunk]
  by_cases z : i<(Weave.input s.2).length
  · rw [List.getElem?_append_left z]
    exact read _ _ z
  rw [List.getElem?_append_right (by omega)]
  have e := Weave.length s.2
  conv => lhs;rw [show i=8*s.2.length+(i-(Weave.input s.2).length) by omega,
    Code.plus,Weave.middleAt]
  apply read
  change i-(Weave.input s.2).length<(second P s).length
  omega

theorem converted (P u : Word) (k i : Nat) (l : i<(chunk P (epoch P u k)).length) :
    high P u (date P u k+i) ↔ (chunk P (epoch P u k))[i]?=some true := by
  change (iterateSource CTS.next (begin P u) (date P u k+i)).tape.head?=some true ↔ _
  rw [Code.plus,begin,date,table,Machine.reached]
  exact iff_of_eq (congrArg (fun x => x=some true) (raw _ _ _ l))

theorem here (P u : Word) (k i : Nat) (l : i+1<(chunk P (epoch P u k)).length) :
    hit P u (date P u k+i) ↔ pair (chunk P (epoch P u k)) i := by
  rw [hit,Nat.add_assoc,converted _ _ _ _ (by omega),converted _ _ _ _ l];rfl

theorem first (P u : Word) (k : Nat) (z : (epoch P u k).2≠[]) :
    hit P u (date P u k) := by
  have d : 0+1<(chunk P (epoch P u k)).length := by
    have l := List.length_pos_iff.mpr z
    rw [chunk,List.length_append,Weave.length];omega
  apply (here P u k 0 d).mpr
  rw [chunk,initial _ _ (by have := List.length_pos_iff.mpr z;rw [Weave.length];omega)]
  cases h : (epoch P u k).2 with
  | nil => contradiction
  | cons b v =>
    rw [Weave.input,List.flatMap_cons,initial _ _ (by cases b <;> decide)]
    cases b <;> simp [pair,letter]

end Rule30.Coupler.Gate
