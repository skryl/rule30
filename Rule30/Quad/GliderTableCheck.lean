import Rule30.Quad.GliderTableDemand

/-!
Ordinary cones are faster over intervals that do not need the
correlated continuation check. A proof can alternate both methods.
-/
namespace Rule30.Quad.Glider.Table
open Ruler Packet Plan.Packed
open Quick.Seven.Library.Steer (Cone.test)
open Center.Masks (full)

inductive Part where
  | cone (ticks keep : Nat)
  | mask (ticks size width promotions : Nat)

def time : Part → Nat
  | .cone t _ => t
  | .mask t _ _ _ => t

def total : List Part → Nat
  | [] => 0
  | u::l => time u+total l

def width (n : Nat) : Part → Nat
  | .cone t k => n-2*t+k
  | .mask _ _ m _ => m

def beats (a p : Nat) : Nat → Bool
  | 0 => true
  | t+1 => agree 2 a (line p) && beats (update 1 a) (p+1) t

def valid (p n a : Nat) : Part → Bool
  | .cone t k =>
    decide (2*t≤n) && Cone.test (2*t) (a >>> (n-2*t)) t k && beats a p t
  | .mask t d m w =>
    need m (evolve a t) d p n a w t == full d

def verify (m b : Nat) (p n a : Nat) : List Part → Bool
  | [] => decide (m≤n) && agree m a b
  | u::l => valid p n a u && verify m b (p+time u) (width n u) (evolve a (time u)) l

variable {x : Row} {j : Int} {p n m a b t : Nat}

private theorem quiet (h : Has x j n a) (fits : 2*t≤n) (ok : beats a p t=true) :
    Stable x j p t := by
  induction t generalizing a p n x with
  | zero => exact fun _ lt => by omega
  | succ t ih =>
    rw [beats,Bool.and_eq_true] at ok
    have pre : Stable x j p 1 := by
      intro i hi
      rw [show i=0 by omega,origin,Nat.add_zero]
      exact h.replace (by omega) ok.1
    rw [Nat.add_comm]
    exact pre.append (ih (after h 1 (m:=n-2) (by omega)) (by omega) ok.2)

theorem portion {u : Part} (h : Has x j n a) (ok : valid p n a u=true) :
    Stable x j p (time u) ∧ Has (frame x (time u)) j (width n u) (evolve a (time u)) := by
  cases u with
  | cone t k =>
    rw [valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨quiet h ok.1.1 ok.2,Lanes.retain h ok.1.1 ok.1.2⟩
  | mask t d m w =>
    rw [valid,beq_iff_eq] at ok
    exact checked h ok

theorem verified {l : List Part} (h : Has x j n a) (ok : verify m b p n a l=true) :
    Stable x j p (total l) ∧ Has (frame x (total l)) j m b := by
  induction l generalizing p n a x with
  | nil =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [total,origin]
    exact ⟨fun _ lt => by omega,h.replace ok.1 ok.2⟩
  | cons u l ih =>
    rw [verify,Bool.and_eq_true] at ok
    obtain ⟨pre,mid⟩ := portion h ok.1
    obtain ⟨rest,e⟩ := ih mid ok.2
    rw [total,add]
    exact ⟨pre.append rest,e⟩

end Rule30.Quad.Glider.Table

namespace Rule30.Quad.Glider.Table
open Ruler Packet Plan.Packed

structure Cut where
  tick : Nat
  len : Nat
  raw : Nat

def Reach (u v : Cut) :=
  ∀ {x : Row} {j : Int},Has x j u.len u.raw →
    Stable x j u.tick (v.tick-u.tick) ∧
      Has (frame x (v.tick-u.tick)) j v.len v.raw

theorem Reach.seq {u v z : Cut} (h : Reach u v) (g : Reach v z)
    (a : u.tick≤v.tick) (b : v.tick≤z.tick) : Reach u z := by
  intro x j r
  obtain ⟨s,t⟩ := h r
  obtain ⟨l,m⟩ := g t
  rw [show z.tick-u.tick=v.tick-u.tick+(z.tick-v.tick) by omega,add]
  exact ⟨s.append (by rw [Nat.add_sub_of_le a];exact l),m⟩

theorem reach {u v : Cut} {l : List Part}
    (ok : verify v.len v.raw u.tick u.len u.raw l=true)
    (time : total l=v.tick-u.tick) : Reach u v := by
  intro x j h
  rw [←time]
  exact verified h ok

end Rule30.Quad.Glider.Table
