import Rule30.DoubleRelayBobbinTrackRetryRailSeekAlarm

/-! Start on the second hold. Trigger exactly the same local operation
at every hold thereafter. The operation uses neither a hold count nor
an absolute clock. Both relative offsets depend on the old memory alone. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Seek.Hold
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
set_option Elab.async false

variable (p : CTS.Program)

def offsets (u : Memory) :=
  let a := phase p u.value u.channel % unit p (u.rank+1)
  (a,a+unit p u.rank)

def accept (u : Memory) (x y : Bool) :=
  take p u (if x=y then none else some x)

def step (u : Memory) (c : Column) :=
  let (a,b) := offsets p u
  accept p u (c a) (c b)

def state (W : Nat → Column) : Nat → Memory
  | 0 => ⟨0,none⟩
  | j+1 => (step p (state W j) (W j)).2

def result (W : Nat → Column) (j : Nat) :=
  (step p (state p W j) (W j)).1

def window (C : Column) (j d : Nat) := C (block p (j+2)+d)

theorem bridge (u : Memory) (C : Column) {j : Nat} (l : u.rank<j+2) :
    step p u (window p C j)=Seek.step p C (j+2) u := by
  simp only [step,offsets,accept,window,Seek.step,seen,probe,if_pos l,first,second,Nat.add_assoc]

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => record p X
local notation "W" => window p F

theorem saved (j : Nat) : state p W j=memory p F (j+2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have l := always p w (show 2≤j+2 by omega)
    rw [state,ih,bridge p _ _ l,show j+1+2=j+2+1 by omega]
    rfl

theorem bounded (j : Nat) :
    let (a,b) := offsets p (state p W j)
    a<b ∧ block p (j+2)+b<block p (j+2+1) := by
  have l := always p w (show 2≤j+2 by omega)
  let u := memory p F (j+2)
  obtain ⟨_,r,s⟩ := inside p l (phase p u.value u.channel)
  rw [saved]
  simp only [offsets,first,second,Nat.add_assoc] at r s ⊢
  unfold u at *
  omega

theorem read (j : Nat) : result p W j=Seek.result p F (j+2) := by
  rw [result,saved,bridge p _ _ (always p w (by omega))]
  rfl

theorem delivered (j : Nat) (h : Option Bool) :
    result p W j=some h ↔
      ∃n,j+2=Queue.Diagonal.date p (3*n+2) ∧ h=(tape p w n).head? := by
  rw [read,emitted]

theorem cofinal (start : Nat) :
    (∃j,start≤j ∧ result p W j=some none) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨j,_,h⟩
    obtain ⟨n,_,e⟩ := (delivered p w j none).mp h
    exact ⟨n,List.head?_eq_none_iff.mp e.symm⟩
  rintro ⟨m,h⟩
  let n := m+start
  have e : (tape p w n).head?=none := by
    have z := remaining (CTS.initial p w) h n
    rw [Nat.sub_eq_zero_of_le (by unfold n;omega)] at z
    exact List.head?_eq_none_iff.mpr (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero z))
  have l := bounded_rank p (3*n+2)
  refine ⟨Queue.Diagonal.date p (3*n+2)-2,by unfold n at *;omega,?_⟩
  exact (delivered p w _ none).mpr ⟨n,by omega,e.symm⟩

variable {m : Nat} (prog : Fin m → Two.Instr (Fin m)) (z : Two.Config (Fin m))
local notation "U" => Fixed.encoding.row (Fixed.input prog z)

theorem fixed (start : Nat) :
    (∃j,start≤j ∧ result Fixed.source (window Fixed.source (record Fixed.source U)) j=some none) ↔
      Halts (Two.step prog) (Two.stopped prog) z :=
  (cofinal Fixed.source (Fixed.input prog z) start).trans (Fixed.correct prog z)

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Seek.Hold
