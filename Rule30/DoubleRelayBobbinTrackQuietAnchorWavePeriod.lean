import Rule30.DoubleRelayBobbinTrackQuietAnchorWaveMotion

/-! Ten sites suffice at the advancing edge. Four more ticks
restore all ten for either value of each distant input. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Wave
open Watched.Control.Motion.Vault.Ray (walk hop readout letter Report)
open Watched.Control.Motion.Vault.Ray (hop_bit walked)
open Watched (Match)
set_option Elab.async false

def payload (a b : Bool) (z : Nat) := a.toNat+128*b.toNat+1024*z
def sweep (k : Nat) := 10+4*k
def depth (k : Nat) := sweep k+6
def seed (k : Nat) (a b : Bool) (z : Nat) := stock (sweep k) false (payload a b z)
def last (a b : Bool) := stock 0 false (edge (payload a b 0) 10)

theorem through {u v : Nat} (h : u%2^10=v%2^10) (i : Nat) (l : i<10) :
    u.testBit i=v.testBit i :=
  (Match.same h i l).trans (Watched.initial v 10 i l).symm

theorem stable {u v : Nat} (h : u%2^10=v%2^10) :
    next u%2^10=next v%2^10 := by
  apply Match.clip
  intro i l
  simp only [next,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,
    through h i l,through h (i-1) (by omega),through h (i-2) (by omega)]

theorem evolves {u v : Nat} (h : u%2^10=v%2^10) (t : Nat) :
    edge u t%2^10=edge v t%2^10 := by
  induction t with
  | zero => exact h
  | succ t ih => exact stable ih

theorem plus (u t r : Nat) : edge u (t+r)=edge (edge u t) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [←Nat.add_assoc,edge,edge,ih]

theorem period (a b : Bool) :
    edge (payload a b 0) 14%2^10=edge (payload a b 0) 10%2^10 := by
  cases a <;> cases b <;> decide +kernel

theorem front (k : Nat) (a b : Bool) (z : Nat) :
    edge (payload a b z) (sweep k)%2^10=edge (payload a b 0) 10%2^10 := by
  induction k with
  | zero =>
    apply evolves
    unfold payload
    omega
  | succ k ih =>
    rw [show sweep (k+1)=sweep k+4 by unfold sweep;omega,plus,evolves ih 4,
      ←plus]
    exact period a b

theorem arrived (k : Nat) (a b : Bool) (z : Nat) :
    walk (seed k a b z) (sweep k)%2^13=last a b%2^13 := by
  have h := advance 0 (sweep k) (payload a b z)
  rw [Nat.zero_add,show phase (sweep k)=false by unfold phase sweep;exact decide_eq_false (by omega)] at h
  rw [seed,h,last]
  apply Match.clip
  intro i g
  rcases show i=0 ∨ i=1 ∨ 2≤i by omega with rfl|rfl|l
  · rw [(head _ _ _).1,(head _ _ _).1]
  · rw [(head _ _ _).2,(head _ _ _).2]
  rw [past _ _ _ _ l,past _ _ _ _ l,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
    through (front k a b z) _ (by omega)]

theorem later (x t j : Nat) : walk x (t+j)=walk (walk x t) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc,walk,walk,ih]

theorem localize (k : Nat) (a b : Bool) (z t i : Nat) (h : i+2*t<13) :
    (walk (seed k a b z) (sweep k+t)).testBit i=(walk (last a b) t).testBit i := by
  rw [later]
  exact walked (arrived k a b z) _ _ h

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Wave
