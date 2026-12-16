import Rule30.TrackSingletonGate

/-! Any accepted low is either a genuine terminal singleton or
one of the last six residual padding commands. -/
namespace Rule30.TrackSingleton
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word queue tip)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false

def state (P w : Word) (k : Nat) : CTS.Config (Shape.table P) :=
  iterateSource CTS.next (boundary P w) k

theorem phase {P w : Word} {k : Nat} (e : queue P w k≠[]) :
    (state P w k).phase.val=k%8 :=
  congrArg Fin.val (HiddenTile.Ivy.Fifo.phase e)

theorem positions (k : Nat) :
    (k%8=2 ∧ goal k=10 ∧ ahead k=30) ∨
    (k%8=4 ∧ goal k=8 ∧ ahead k=20) ∨
    (k%8=6 ∧ goal k=10 ∧ ahead k=10) ∨ goal k=0 := by
  unfold goal ahead
  split <;> omega

theorem threshold (P w : Word) (k : Nat) (a : 0<goal k)
    (l : (queue P w k).length=goal k) (h : tip (queue P w k)=true) :
    (state P w k=Timing.warning P ∧ ahead k=30) ∨
    (state P w k=closing P ∧ ahead k=20) ∨
    (state P w k=pulse P ∧ ahead k=10) := by
  have r := (guarded P w k).1
  have e := phase (P:=P) (w:=w) (k:=k) (by intro z;rw [z] at l;simp at l;omega)
  have g := positions k
  have v : ∃u,queue P w k=true::u := by
    cases c : queue P w k with
    | nil => rw [c] at h;cases h
    | cons b u => rw [c] at h;exact ⟨u,by rw [show b=true from h]⟩
  obtain ⟨u,y⟩ := v
  rw [y,List.length_cons] at l
  rw [y] at r
  have z := r.single (by omega)
  change (state P w k).tape=_ at y
  cases d : state P w k with
  | mk i v =>
    rw [d] at e y
    change i.val=k%8 at e
    change v=_ at y
    rw [y,z]
    rcases g with g|g|g|g
    · left
      rw [show u.length=9 by omega]
      refine ⟨?_,g.2.2⟩
      rw [show i=(Timing.warning P).phase from Fin.ext (show i.val=2 by omega)]
      rfl
    · right;left
      rw [show u.length=7 by omega]
      refine ⟨?_,g.2.2⟩
      rw [show i=(closing P).phase from Fin.ext (show i.val=4 by omega)]
      rfl
    · right;right
      rw [show u.length=9 by omega]
      refine ⟨?_,g.2.2⟩
      rw [show i=(pulse P).phase from Fin.ext (show i.val=6 by omega)]
      rfl
    omega

theorem endsPad {p : CTS.Program} (i : Fin p.size) (n : Nat) :
    Ends (⟨i,pad n⟩ : CTS.Config p) n := by
  induction n generalizing i with
  | zero =>
    intro j
    exact iff_of_true (Timing.sticky (c:=(⟨i,pad 0⟩ : CTS.Config p)) rfl j) (Nat.zero_le _)
  | succ n ih =>
    intro j
    cases j with
    | zero => exact iff_of_false (by simp [CTS.halted,iterateSource,pad,List.replicate_succ]) (by omega)
    | succ j =>
      rw [iterateSource,Nat.succ_le_succ_iff]
      exact ih _ _

variable {P w : Word} {k : Nat}

theorem shorter (l : (queue P w k).length<goal k) (e : 0<(queue P w k).length) :
    (queue P w k).length≤6 ∧ Ends (boundary P w) (k+(queue P w k).length) := by
  obtain ⟨a,m⟩ := guarded P w k
  have b := m (by intro h;rw [h] at e;cases e)
  have g := positions k
  have f : (queue P w k).length≤6 := by omega
  refine ⟨f,?_⟩
  have v : state P w k=⟨(state P w k).phase,pad (queue P w k).length⟩ := by
    conv => rhs;arg 2;rw [←a.short f]
    rfl
  exact (endsPad _ _).earlier v e

theorem accepted (q : Clock) (hP : 0<P.length) (m : contact q k (queue P w k)=false) :
    Ends (boundary P w) (k+ahead k) ∨
      ∃d,0<d ∧ d≤6 ∧ Ends (boundary P w) (k+d) := by
  obtain ⟨e,a,l⟩ := opportunity _ _ _ m
  rcases Nat.lt_or_eq_of_le l with f|f
  · exact Or.inr ⟨_,e,shorter f e⟩
  have b := ((response q k _ a (Nat.le_of_eq f.symm)).mp m).2
  left
  rcases threshold P w k a f b with ⟨v,g⟩|⟨v,g⟩|⟨v,g⟩
  · rw [g];exact (warn_ends hP).earlier v (by decide)
  · rw [g];exact (closing_ends hP).earlier v (by decide)
  rw [g];exact (pulse_ends hP).earlier v (by decide)

end Rule30.TrackSingleton
