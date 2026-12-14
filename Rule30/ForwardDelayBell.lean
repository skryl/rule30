import Rule30.ForwardDelayRun

/-!
The slot count can be supplied by a third timer. During a visit
the controller sees only two samples per unlocked slot and the
first wall tick. No comparison of the numerical timer values is
needed. The timers themselves are external resources.
-/
namespace Rule30.ForwardDelay
open Ruler (frame)
open CTS (Program Config)
open ForwardSlice (combine)

def bell (W t : Nat) := 0<t ∧ W∣t

def Burst (H W : Nat) (p q : Port) :=
  ∃ n, q=slots H p n ∧ bell W (2*H*n) ∧ ∀ i<n, ¬bell W (2*H*i)

theorem burst {H W n : Nat} (h : 0<H) (a : 0<n) (e : W=2*H*n) (p q : Port) :
    Burst H W p q ↔ q=slots H p n := by
  have t : 0<2*H := by omega
  have hit : bell W (2*H*n) := ⟨Nat.mul_pos t a,by rw [e];exact Nat.dvd_refl _⟩
  have prior (i : Nat) (u : i<n) (f : bell W (2*H*i)) : False := by
    have b := Nat.le_of_dvd f.1 f.2
    rw [e] at b
    exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left u t) b
  constructor
  · rintro ⟨i,rfl,f,g⟩
    have k : i=n := by
      rcases Nat.lt_or_ge i n with l|r
      · exact False.elim (prior _ l f)
      rcases Nat.eq_or_lt_of_le r with m|m
      · exact m.symm
      exact False.elim (g _ m hit)
    rw [k]
  exact fun u => ⟨n,u,hit,prior⟩

def Ringing (s : Rig) (r : Reading) :=
  let U := s.clock.front
  let W := s.clock.wall
  ∃ a b : Port,
    Burst (2*U) (16*W) ⟨s.scene,none⟩ a ∧
    Burst (4*U) (64*W) ⟨frame a.scene (2*U),none⟩ b ∧
    r=⟨b.scene,combine (a.held.getD false) (b.held.getD false)⟩

theorem ringing {s : Rig} (h : 0<s.clock.front)
    (e : s.clock.wall=s.clock.front*s.clock.front) (r : Reading) :
    Ringing s r ↔ r=s.sense := by
  let U := s.clock.front
  let W := s.clock.wall
  have a : 16*W=2*(2*U)*(4*U) := by
    unfold W U
    rw [e,←Nat.mul_assoc 2 2,Nat.mul_mul_mul_comm]
  have b : 64*W=2*(4*U)*(8*U) := by
    unfold W U
    rw [e,←Nat.mul_assoc 2 4,Nat.mul_mul_mul_comm]
  unfold Ringing
  dsimp only
  unfold U W at a b
  simp only [burst (by omega) (by omega) a,
    burst (by omega) (by omega) b]
  simp only [Rig.sense,read,visit,show 2*(2*s.clock.front)=4*s.clock.front by omega,
    show 4*(2*s.clock.front)=8*s.clock.front by omega]
  constructor
  · rintro ⟨_,_,rfl,rfl,u⟩
    exact u
  exact fun u => ⟨_,_,rfl,rfl,u⟩

theorem Active.ringing {p : Program} {v : Config p} {s : Rig} (h : Active v s)
    (r : Reading) : Ringing s r ↔ r=s.sense := by
  obtain ⟨j,_,_,e,_⟩ := h
  exact ForwardDelay.ringing (by rw [e];exact positive p j) (by rw [e];rfl) r

end Rule30.ForwardDelay
