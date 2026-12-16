import Rule30.DoubleRelayBobbinTrackQuietTrioShift

/-! Compress three sparse digits into one raw Rule 30 sample. The
clock's half-period flip always supplies a low followed by two highs.
A shift of four gives the third required high automatically. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Block
open TrackBeacon (clock)
open HiddenTile.Ivy.Fifo (Word)
open Tight (Good)
set_option Elab.async false

def pin (j t : Nat) := clock.row t (clock.tap (j+2))
def phase (j t n : Nat) := pin j (t+2^j*n)

def Calibrated (j t : Nat) :=
  pin j t=false ∧ pin j (t+2^j)=true ∧ pin j (t+2^j*2)=true

def Ready (f : Nat → Bool) (i : Nat) := f i=false ∧ f (i+1)=true ∧ f (i+2)=true

instance (f : Nat → Bool) (i : Nat) : Decidable (Ready f i) := by unfold Ready;infer_instance

def seek (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if Ready f n then n else seek f n

private theorem found (f : Nat → Bool) {m i : Nat} (l : i<m) (h : Ready f i) :
    Ready f (seek f m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [seek]
    split
    · assumption
    rename_i e
    exact ih (by by_cases c : i=m; · exact False.elim (e (c ▸ h))
                 omega)

theorem flip (j t : Nat) : Trio.Flip (phase j t) 4 := by
  intro i
  rw [phase,phase,Nat.mul_add,←Nat.add_assoc,pin,pin,
    show 2^j*4=2^(j+2) by rw [Nat.pow_add]]
  exact Bool.eq_not_of_ne (clock.front _ _).1

def tune (j t : Nat) := t+2^j*seek (phase j t) 12

theorem tuned (j t : Nat) : Calibrated j (tune j t) := by
  obtain ⟨i,l,h⟩ := Trio.consecutive (n:=2) (flip j t)
  have f := found (phase j t) (m:=12) (i:=i) l h
  unfold Ready phase at f
  rw [Nat.mul_add,Nat.mul_one,←Nat.add_assoc,Nat.mul_add,←Nat.add_assoc] at f
  exact f

theorem stable {j n : Nat} (l : j+3≤n) (t r : Nat) :
    pin j (t+2^n*r)=pin j t :=
  clock.periodic t n r _ (clock.decreasing (by omega))

theorem more {j n t : Nat} (h : Calibrated j t) (l : j+3≤n) (r : Nat) :
    Calibrated j (t+2^n*r) := by
  unfold Calibrated
  rw [stable l,Nat.add_right_comm t _ (2^j),stable l,
    Nat.add_right_comm t _ (2^j*2),stable l]
  exact h

def base (j : Nat) : Nat → Nat
  | 0 => 2^(j+1)
  | n+1 => tune (j+3*n) (base j n)

theorem works (j n : Nat) {i : Nat} (l : i<n) :
    Calibrated (j+3*i) (base j n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [base]
    by_cases e : i=n
    · subst i;exact tuned _ _
    exact more (ih (by omega)) (n:=j+3*n) (by omega) _

theorem floor (j n : Nat) : 2^(j+1)≤base j n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [base,tune];omega

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Block
