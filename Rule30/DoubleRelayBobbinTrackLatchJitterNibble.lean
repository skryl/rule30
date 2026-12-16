import Rule30.DoubleRelayBobbinTrackLatchJitterStrobeRun

/-! Four bits of the odd part of an arbitrary retained strobe gap
determine both the opening head and whether any dates went missing. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Interval (oddPart)
open TrackClock (strobes)
open Strobe (factor)
set_option Elab.async false

def nibble (d : Nat) := oddPart d/8%16
def high (d : Nat) := decide (nibble d=1 ∨ nibble d%8≥4)
def next (d : Nat) := decide (nibble d<2)

private theorem long (v : Word) (q : Nat) (h : 3≤v.length)
    (f : (factor v*q+Queue.body v+4)%1024=0) :
    (q/8%16=1 ∨ q/8%16%8≥4 ↔ v.headD false=true) ∧ 2≤q/8%16 := by
  obtain ⟨a,b,c,w,rfl⟩ : ∃a b c w,v=a::b::c::w := by
    cases v with
    | nil => contradiction
    | cons a v =>
      cases v with
      | nil => contradiction
      | cons b v =>
        cases v with
        | nil => contradiction
        | cons c v => exact ⟨a,b,c,v,rfl⟩
  have := Queue.twice w
  cases a <;> cases b <;> cases c <;> simp [factor,Queue.body,Bool.toNat] at f ⊢ <;> omega

private theorem short (v : Word) (q z m : Nat) (h : 5≤v.length)
    (l : 1≤z) (s : z≤2)
    (f : factor v*q+Queue.body (v.take z)+4 =
      2^(3*z)*(4+2^(3*(v.length-z)+1)*m)) :
    (q/8%16=1 ∨ q/8%16%8≥4 ↔ v.headD false=true) ∧ (q/8%16<2 ↔ z=1) := by
  obtain ⟨c,e⟩ := Nat.pow_dvd_pow 2 (show 10≤3*z+(3*(v.length-z)+1) by omega)
  rw [Nat.mul_add,←Nat.mul_assoc,←Nat.pow_add,e,Nat.mul_assoc] at f
  cases v with
  | nil => contradiction
  | cons a v =>
    cases v with
    | nil => contradiction
    | cons b w =>
      have : z=1 ∨ z=2 := by omega
      rcases this with rfl|rfl <;> cases a <;> cases b <;>
        simp [factor,Queue.body,Bool.toNat] at f ⊢ <;> omega

variable {p : CTS.Program} {w : Word} {k t : Nat}

theorem identifies (live : ∀i,line p w i≠[]) (width : 5≤(line p w k).length)
    (l : k<t) (e : Nat) :
    let d := 2^e*(strobes p w t-strobes p w k)
    high d=(line p w k).headD false ∧ (next d=true ↔ t=k+1) := by
  let q := oddPart (2^e*(strobes p w t-strobes p w k))
  dsimp only
  rw [high,next,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  unfold nibble
  by_cases s : t-k≤2
  · obtain ⟨m,f⟩ := Strobe.partial_gap live l e (by omega)
    have b := short _ q _ _ width (by omega) s f
    exact ⟨b.1,b.2.trans (by omega)⟩
  have f : (factor (line p w k)*q+Queue.body (line p w k)+4)%1024=0 := by
    unfold q
    rw [Strobe.gap live l e]
    have g := Queue.twice (line p w t)
    obtain ⟨m,r⟩ := Nat.pow_dvd_pow 2 (show 9≤3*(t-k) by omega)
    rw [r,Nat.mul_assoc,show Queue.body (line p w t)+4=2*(Queue.body (line p w t)/2+2) by omega,
      Nat.mul_left_comm m 2,←Nat.mul_assoc]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 1024 _)
  have a := long _ q (by omega) f
  exact ⟨a.1,iff_of_false (Nat.not_lt_of_ge a.2) (by omega)⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent
