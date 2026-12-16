import Rule30.DoubleRelayBobbinTrackQuietBlock
import Rule30.DoubleRelayBobbinTrackQuietTrioWords

/-! A bank of n probes at ranks three apart checks the first 3n
digits. The sample instant is shared by all probes. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Block
open TrackBeacon (clock)
open HiddenTile.Ivy.Fifo (Word)
open Trio (Spaced)
set_option Elab.async false

def Low (j n t : Nat) := ∀i,i<n → pin (j+3*i) t=false
def Bank (j n t : Nat) := ∀i,i<n → Calibrated (j+3*i) t

variable {j n t d : Nat} {u : Word}

theorem mark (h : Calibrated j t) {i : Nat} (l : i<3) :
    pin j (t+2^j*2^i)=true := by
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl
  · rw [Nat.pow_zero,Nat.mul_one];exact h.2.1
  · exact h.2.2
  rw [←Nat.pow_add,pin,Bool.eq_not_of_ne (clock.front _ (j+2)).1]
  change (!pin j t)=true
  rw [h.1];rfl

theorem step (h : Calibrated j t) (s : Spaced d u)
    (l : pin j (t+2^j*number u)=false) :
    ∃v e, Spaced e v ∧ number u=2^3*number v := by
  rcases Trio.front (n:=3) s (by decide) with a|⟨i,r,b,c⟩
  · exact a
  rw [c,Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc,←Nat.pow_add 2 j 3,
    stable (Nat.le_refl _),mark h b] at l
  contradiction

theorem digits (h : Bank j n t) (s : Spaced d u) (l : Low j n (t+2^j*number u)) :
    2^(3*n) ∣ number u := by
  induction n generalizing j u d with
  | zero => simp
  | succ n ih =>
    obtain ⟨v,e,r,a⟩ := step (j:=j) (h 0 (by omega)) s (l 0 (by omega))
    have b : Bank (j+3) n t := by
      intro i q
      rw [show j+3+3*i=j+3*(i+1) by omega]
      exact h (i+1) (by omega)
    have c : Low (j+3) n (t+2^(j+3)*number v) := by
      rw [a,←Nat.mul_assoc,←Nat.pow_add] at l
      intro i q
      rw [show j+3+3*i=j+3*(i+1) by omega]
      exact l (i+1) (by omega)
    rw [a,show 3*(n+1)=3+3*n by omega,Nat.pow_add]
    exact Nat.mul_dvd_mul_left _ (ih b r c)

theorem converse (h : Bank j n t) (e : 2^(3*n) ∣ number u) :
    Low j n (t+2^j*number u) := by
  obtain ⟨r,a⟩ := e
  rw [a,←Nat.mul_assoc,←Nat.pow_add]
  intro i l
  rw [stable (by omega)]
  exact (h i l).1

theorem read (h : Bank j n t) (s : Spaced d u) :
    Low j n (t+2^j*number u) ↔ 2^(3*n) ∣ number u :=
  ⟨digits h s,converse h⟩

theorem bank (j n r : Nat) : Bank j n (base j n+2^(j+3*n)*r) :=
  fun _ l => more (works j n l) (by omega) r

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Block
