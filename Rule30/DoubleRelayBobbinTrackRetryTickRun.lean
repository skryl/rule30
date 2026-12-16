import Rule30.DoubleRelayBobbinTrackRetryTickProbe
import Rule30.DoubleRelayBobbinTrackRetryWallEdit

/-! Every command, including an original command before the width
has been learned, is reported by the one-bit contact recurrence. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Tick
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable (p : CTS.Program) (Y : World)

theorem grows {j k : Nat} (l : j<k) : (point p Y j).date<(point p Y k).date := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : j=k
    · subst j;exact forward ..
    exact Nat.lt_trans (ih (by omega)) (forward ..)

theorem unbounded (j : Nat) : j≤(point p Y j).date := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => exact Nat.lt_of_le_of_lt ih (forward ..)

theorem at_contact (j : Nat) :
    report p Y (point p Y j).date ↔ (action p Y j).report=some none := by
  constructor
  · rintro ⟨k,a,b⟩
    rcases Nat.lt_trichotomy k j with h|rfl|h
    · have := grows p Y h;omega
    · exact b
    have := grows p Y h;omega
  exact fun b => ⟨j,rfl,b⟩

theorem from_bits {Z : World} {k : Nat}
    (h : ∀i,i<k → let q := point p Y i; Z q.date q.site=Y q.date q.site) :
    point p Z k=point p Y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a := ih (fun i l => h i (by omega))
    have b := h k (Nat.lt_succ_self _)
    dsimp only at b
    rw [follow,follow,action,action]
    simp only [a,b]

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => Rail.record p X
local notation "S" => Rail.Seek.memory p F
local notation "V" => round p (run X)
local notation "D" => Queue.Diagonal.date p

theorem projected (k : Nat) : (V k).u=S k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have l : k≤D (V k).u.rank := by rw [ih];exact Wall.seeking p w k
    rw [round,matched w (valid p (run X) k) l,ih]
    rfl

theorem equivalent (k : Nat) :
    (action p (run X) (2*k+1)).report=Rail.Seek.result p F k := by
  have l : k≤D (V k).u.rank := by rw [projected];exact Wall.seeking p w k
  rw [second_action p (run X) k (pair p (run X) k).2,matched w (valid p (run X) k) l,projected]
  rfl

theorem delivered (j : Nat) (h : Option Bool) :
    (action p (run X) j).report=some h ↔
      ∃n,j=2*D (3*n+2)+1 ∧ h=(tape p w n).head? := by
  constructor
  · intro e
    obtain ⟨k,y⟩ : ∃k,j=2*k ∨ j=2*k+1 := ⟨j/2,by omega⟩
    rcases y with rfl|rfl
    · rw [first_action p (run X) k (pair p (run X) k).1] at e
      contradiction
    rw [equivalent,Rail.Seek.emitted] at e
    obtain ⟨n,rfl,g⟩ := e
    exact ⟨n,rfl,g⟩
  rintro ⟨n,rfl,rfl⟩
  rw [equivalent,Rail.Seek.online]

theorem cofinal (cut : Nat) :
    (∃t,cut≤t ∧ report p (run X) t) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,_,j,_,h⟩
    obtain ⟨n,_,e⟩ := (delivered p w j none).mp h
    exact ⟨n,List.head?_eq_none_iff.mp e.symm⟩
  rintro ⟨m,h⟩
  let n := m+cut
  have z := remaining (CTS.initial p w) h n
  rw [Nat.sub_eq_zero_of_le (by unfold n;omega)] at z
  have e : (tape p w n).head?=none :=
    List.head?_eq_none_iff.mpr (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero z))
  let j := 2*D (3*n+2)+1
  have l := (Queue.Diagonal.budget p (3*n+2)).1
  exact ⟨_,Nat.le_trans (by unfold j n;unfold n at l;omega) (unbounded p (run X) j),
    j,rfl,(delivered p w j none).mpr ⟨n,rfl,e.symm⟩⟩

variable {m : Nat} (prog : Fin m → Two.Instr (Fin m)) (z : Two.Config (Fin m))
local notation "U" => Fixed.encoding.row (Fixed.input prog z)

theorem fixed (cut : Nat) :
    (∃t,cut≤t ∧ report Fixed.source (run U) t) ↔ Halts (Two.step prog) (Two.stopped prog) z :=
  (cofinal Fixed.source (Fixed.input prog z) cut).trans (Fixed.correct prog z)

end Rule30.DoubleRelay.Bobbin.Track.Retry.Tick
