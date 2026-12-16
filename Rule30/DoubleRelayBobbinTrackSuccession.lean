import Rule30.DoubleRelayBobbinTrackThree
import Rule30.DoubleRelayBobbinTrackContact

/-! In the high-only stream there are no clocks between consecutive
symbols. The next phase differs by two exactly when ten commands
separate the two highs. No inference is made from a momentary snapshot
of three positions in the queue. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {q : CTS.Program} {P w : Word}

/-- At each pop the residue is the literal phase of that command. -/
def Pop (x : CTS.Config q) (t r : Nat) :=
  High x t ∧ (iterateSource CTS.next x t).phase.val=r

def Adjacent (x : CTS.Config q) (i j : Nat) :=
  i<j ∧ ∀ k,i<k → k<j → ¬High x k

def Sequence246 (x : CTS.Config q) :=
  ∃i j k,Pop x i 2 ∧ Adjacent x i j ∧ Pop x j 4 ∧ Adjacent x j k ∧ Pop x k 6

namespace Pop
open Weave (Machine State)
open TrackSignal (Safe)

theorem phase {x : Word} {i r : Nat} (h : Pop (CTS.initial q x) i r) :
    i%q.size=r := by
  obtain ⟨t,g⟩ := Contact.opens (p:=q) (w:=x) (n:=i) (by
    have b := h.1
    intro e
    rw [High,show (iterateSource CTS.next (CTS.initial q x) i).tape=[] from e] at b
    contradiction)
  exact g.phase.symm.trans h.2

private theorem apart {x : CTS.Config q} {n a : Nat} (h : Triple.Aligned a x.tape)
    (b : n<x.tape.length) (u : High x n) (v : High x (n+2)) : False := by
  have t := h.2 n ((Timing.cut x n b).2.symm.trans u)
  have s := h.2 _ ((Timing.cut x (n+2) (by omega)).2.symm.trans v)
  omega

theorem skip_two (c : Weave.Table) (s : State) (i : Nat)
    (f : High (Weave.start c s) i) (g : High (Weave.start c s) (i+2)) : False := by
  induction i using Nat.strongRecOn generalizing s with
  | ind i ih =>
    have d : s.2≠[] := by
      intro e
      have l : (Weave.start c s).tape=[] := (Weave.empty s.2).mpr e
      rw [High,Timing.sticky l] at f
      contradiction
    have pos := List.length_pos_iff.mpr d
    by_cases r : i<8*s.2.length
    · exact apart (Triple.first s.2) (by change i<(Weave.input s.2).length;rw [Weave.length]; exact r) f g
    by_cases t : i<Weave.cost c s
    · rw [High,show i=8*s.2.length+(i-8*s.2.length) by omega,
        Code.plus,Weave.middleAt] at f
      rw [High,show i+2=8*s.2.length+(i-8*s.2.length+2) by omega,
        Code.plus,Weave.middleAt] at g
      exact apart (Triple.second (Weave.stream c s)) (by change _<(Weave.middle (Weave.stream c s)).length;unfold Weave.cost at t;omega) f g
    have a : 0<Weave.cost c s := by unfold Weave.cost;omega
    rw [High,show i=Weave.cost c s+(i-Weave.cost c s) by omega,Code.plus,Weave.step] at f
    rw [High,show i+2=Weave.cost c s+(i-Weave.cost c s+2) by omega,
      Code.plus,Weave.step] at g
    exact ih (i-Weave.cost c s) (by omega) _ f g

private theorem lows {x : CTS.Config q} {d n : Nat} (g : Safe d x.tape)
    (u : High x n) (v : ∀i,i<n → ¬High x i) : d+n≤12 := by
  induction n generalizing x d with
  | zero =>
    rcases x with ⟨p,_|⟨b,w⟩⟩
    · contradiction
    cases b
    · exact False.elim (Bool.false_ne_true (Option.some.inj (show some false=some true from u)))
    exact g.1
  | succ n ih =>
    rcases x with ⟨p,_|⟨b,w⟩⟩
    · rw [High,Timing.sticky (c:=(⟨p,[]⟩ : CTS.Config q)) rfl] at u
      contradiction
    cases b
    · have z := ih (x:=CTS.next ⟨p,false::w⟩) (d:=d+1) g u
        (fun i t => v (i+1) (by omega))
      omega
    exact False.elim (v 0 (by omega) rfl)

theorem gap {i j : Nat} (hP : P≠[]) (a : Adjacent (boundary P w) i j)
    (u : High (boundary P w) j) : j≤i+13 := by
  have l := a.1
  obtain ⟨d,p⟩ := TrackSignal.legal hP w (i+1)
  let x := iterateSource CTS.next (boundary P w) (i+1)
  have t : High x (j-(i+1)) := by
    rw [High,show x=_ from rfl,←Code.plus,Nat.add_sub_of_le (by omega)]
    exact u
  have z := lows (x:=x) p t (by
    intro k e h
    unfold x High at h
    rw [←Code.plus] at h
    exact a.2 (i+1+k) (by omega) (by omega) h)
  omega

theorem ten {i j r : Nat} (hP : P≠[]) (u : Pop (boundary P w) i r)
    (a : Adjacent (boundary P w) i j) (v : Pop (boundary P w) j (r+2)) :
    j=i+10 := by
  have x : i%8=r := phase (q:=Shape.table P) (x:=Weave.input w) u
  have y : j%8=r+2 := phase (q:=Shape.table P) (x:=Weave.input w) v
  have l := a.1
  have b := gap hP a v.1
  have f : j≠i+2 := by
    intro h;subst j;exact skip_two (machine P).compile (false,w) i u.1 v.1
  omega

end Pop
end Rule30.DoubleRelay.Bobbin.Track
