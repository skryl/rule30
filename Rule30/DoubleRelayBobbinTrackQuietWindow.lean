import Rule30.DoubleRelayBobbinTrackQuietReader
import Rule30.DoubleRelayBobbinTrackSingleton

/-! An exact threshold for a 13-command moving window. Its first low
window starts nine commands before exhaustion. All later windows are
low as well, including those lying wholly after exhaustion. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet
open HiddenTile.Ivy.Fifo (Word line)
open TrackSignal (Safe)
set_option Elab.async false

def Dark (s : Nat → Bool) (j : Nat) := ∀i,i<13 → s (j+i)=false
def Forever (s : Nat → Bool) (j : Nat) := ∀i,j≤i → s i=false

theorem Forever.dark {s : Nat → Bool} {j : Nat} (h : Forever s j) : Dark s j :=
  fun i _ => h (j+i) (Nat.le_add_right _ _)

private theorem safe {q : CTS.Program} {x : CTS.Config q} {d : Nat}
    (e : Safe d x.tape) (g : ∀i,d+i<13 → (iterateSource CTS.next x i).tape.headD false=false) :
    d≤9 ∧ (iterateSource CTS.next x (9-d)).tape=[] := by
  suffices a : ∀ (w : Word) (p : Fin q.size) (d : Nat), Safe d w →
      (∀i,d+i<13 → (iterateSource CTS.next (⟨p,w⟩ : CTS.Config q) i).tape.headD false=false) →
      d≤9 ∧ (iterateSource CTS.next (⟨p,w⟩ : CTS.Config q) (9-d)).tape=[] from
    a _ _ _ e g
  intro w
  induction w with
  | nil => intro p d h _;exact ⟨h,Timing.sticky rfl _⟩
  | cons b w ih =>
    intro p d h u
    cases b
    · obtain ⟨a,f⟩ := ih (CTS.next (⟨p,false::w⟩ : CTS.Config q)).phase (d+1) h (fun i l => u (i+1) (by omega))
      refine ⟨by omega,?_⟩
      rw [show 9-d=(9-(d+1))+1 by omega]
      exact f
    have l : d≤12 := h.1
    exact False.elim (Bool.false_ne_true (u 0 (by omega)).symm)

variable {P w : Word}

def stream (P w : Word) := bit (Shape.table P) (Weave.input w).length (board (Weave.input w))

theorem raw (P w : Word) (j : Nat) :
    stream P w j=(iterateSource CTS.next (boundary P w) j).tape.headD false :=
  exact_bits _ _ j

theorem soon (hP : P≠[]) {j : Nat} (h : Dark (stream P w) j) :
    CTS.halted (iterateSource CTS.next (boundary P w) (j+9)) := by
  obtain ⟨d,a⟩ := TrackSignal.legal hP w j
  have e := safe (q:=Shape.table P) (x:=iterateSource CTS.next (boundary P w) j) a
    (fun i l => by rw [←Code.plus,←raw];exact h i (by omega))
  rw [show j+9=j+(9-d)+d by omega,Code.plus,Code.plus]
  exact Timing.sticky e.2 _

theorem quiet_tail (P : Word) {n : Nat} (h : 0<n) :
    (iterateSource CTS.next (pulse P) n).tape.headD false=false := by
  by_cases z : 10≤n
  · have a : (iterateSource CTS.next (pulse P) 10).tape=[] := rfl
    rw [show n=10+(n-10) by omega,Code.plus,Timing.sticky a]
    rfl
  have e : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem permanent (hP : P≠[]) (a : Approaches P w) {j : Nat}
    (h : CTS.halted (iterateSource CTS.next (boundary P w) (j+9))) :
    Forever (stream P w) j := by
  obtain ⟨k,g⟩ := (a ⟨j+9,h⟩).last10 (List.length_pos_iff.mpr hP)
  have e := ((a.ten (List.length_pos_iff.mpr hP) k).mp g (j+9)).mp h
  intro i hi
  rw [raw,show i=k+(i-k) by omega,Code.plus,g]
  exact quiet_tail P (by omega)

theorem threshold (hP : P≠[]) (a : Approaches P w) (j : Nat) :
    Dark (stream P w) j ↔ CTS.halted (iterateSource CTS.next (boundary P w) (j+9)) :=
  ⟨soon hP,fun h => (permanent hP a h).dark⟩

theorem onset (hP : P≠[]) (a : Approaches P w) {K : Nat}
    (h : Ends (boundary P w) K) (j : Nat) :
    Dark (stream P w) j ↔ K-9≤j := by
  rw [threshold hP a,h]
  omega

theorem missed (hP : P≠[]) (a : Approaches P w) (t : Nat) :
    (∃j,t≤j ∧ Dark (stream P w) j) ↔ Weave.Stops (machine P).compile (false,w) := by
  constructor
  · rintro ⟨j,_,h⟩
    exact ⟨j+9,soon hP h⟩
  rintro ⟨k,h⟩
  refine ⟨k+t,Nat.le_add_left _ _,(threshold hP a _).mpr ?_⟩
  rw [Nat.add_assoc,Code.plus]
  exact Timing.sticky h _

end Rule30.DoubleRelay.Bobbin.Track.Quiet
