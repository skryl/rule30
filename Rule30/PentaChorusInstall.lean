import Rule30.PentaChorusTrace

/-! One installation for an appointment, using a deadline independent
of the supplied input word and any measured bit. -/
namespace Rule30.Penta.Chorus
open Rotor.Front.Pair.Compass
open Queue (launch skip limit data panel)
open Queue.Flare
open HiddenTile.Ivy.Fifo (Word line table)
open TrackOrigin (board)
open DoubleRelay.Bobbin.Track
set_option Elab.async false

variable (c p : CTS.Program) (w : Word) (n r : Nat) (e : Bool)

def device (H : Nat) :=
  mount H (Observer.row c w) (tick c p w n r e) (pin c p w n r e)

def shift (H : Nat) := delta H (tick c p w n r e) (pin c p w n r e)

def status (p : CTS.Program) (w : Word) (n : Nat) (e : Bool) :=
  if e then line p w n=[] else (line p w n).head?=some true

theorem valid :
    run (Observer.row c w) (tick c p w n r e) (pin c p w n r e)=true ↔ status p w n e := by
  rw [actual,value,status]
  cases e
  · exact Observer.actualHead ..
  exact Observer.actual ..

theorem retained (H : Nat) (j u : Nat) (l : j≤rank n e) :
    let q := (board c w).tap j
    run (device c p w n r e H) u (q+↑u+shift c p w n r e H)=run (Observer.row c w) u (q+↑u) := by
  intro q
  apply Slot.retained
  rw [pin,Int.add_sub_cancel,Int.add_sub_cancel]
  rcases Nat.eq_or_lt_of_le l with rfl|a
  · exact Int.le_refl _
  exact Int.le_of_lt ((board c w).decreasing a)

theorem signal {H : Nat} (h : tick c p w n r e≤H) :
    Report (device c p w n r e H) H (status p w n e) :=
  (Slot.report ⟨h,hour ..⟩ _ _).of_iff (valid ..)

theorem intervention {H : Nat} (h : tick c p w n r e≤H) :
    Column.detects (Quiet.Beam.veto (device c p w n r e H)
      (tick c p w n r e) (place H (tick c p w n r e))) ↔ ¬status p w n e := by
  rw [←(signal c p w n r e h).detects]
  exact Slot.flipped ⟨h,hour ..⟩ _ _

theorem mono {N R : Nat} (m : Nat) (u : n≤N) (v : r≤R) :
    horizon c p n r m≤horizon c p N R m := by
  rw [horizon,horizon]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · have := Nat.mul_le_mul_left (width p) u
      unfold size
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by omega)

theorem common {m N R : Nat} (h : w.length≤m) (u : n≤N) (v : r≤R) :
    Report (device c p w n r e (horizon c p N R m)) (horizon c p N R m) (status p w n e) :=
  signal c p w n r e (Nat.le_trans (room c p w n r e m h) (mono c p n r m u v))

end Rule30.Penta.Chorus
