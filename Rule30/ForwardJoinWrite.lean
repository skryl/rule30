import Rule30.ForwardJoinSetup

/-!
An output leg holds the front rays. The marker continues east,
moves west from its release to the next contact, then continues
east again. This describes every intermediate site from the
actual trip and release, including multi-digit productions.
-/
namespace Rule30.ForwardJoin
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Pulse (Word)
open ForwardBounce (Desk coast)
open ForwardRhythm (Edge Trip Write Signal Turn depart inbound outbound)
open ForwardEdge (compare)
open ForwardLocal (now)

def Driven (d : Nat) (z : Edge) (v : Bool) (x : Desk) (t : Nat) (y : Edge) (u : Nat) :=
  let a := now d x
  let r := now d (coast d x t)
  ∃ b, Trip d z 0 2 (outbound v) a b ∧
    let c := compare d z.port a b
    Trip d z 9 4 (inbound c) b r ∧ ∃ s, Signal d z (depart c) s ∧
      b<s ∧ s<u ∧ Turn d z c u y ∧ now d y.port.pose<r

def rear (z y : Edge) (u r : Nat) := min (z.port.pose.lag+(r-u)) y.port.pose.lag

inductive During (d : Nat) : Word → Desk → Edge → Prop
  | current {v w x z t y u r} : Driven d z v x t y u → now d x≤r →
      r≤now d (coast d x t) →
      cross r x.lag (rear z y u r) (frame x.scene (r-now d x) 0) →
      During d (v::w) x z
  | next {v w x z t y} : Write d z v x t y → During d w (coast d x t) y →
      During d (v::w) x z

variable {d t u j : Nat} {z y : Edge} {x : Desk} {v : Bool} {w : Word}

theorem driven : Write d z v x t y ↔ ∃ r, Driven d z v x t y r := by
  constructor
  · rintro ⟨b,g,h,s,r,k⟩
    exact ⟨r,b,g,h,s,k⟩
  rintro ⟨r,b,g,h,s,k⟩
  exact ⟨b,g,h,s,r,k⟩

theorem Driven.path (k : Driven d z v x t y u) :
    z.port.pose.lag≤y.port.pose.lag ∧ now d x<u ∧
    now d y.port.pose=u+(y.port.pose.lag-z.port.pose.lag) ∧
    now d y.port.pose<now d (coast d x t) := by
  obtain ⟨_,h,_,_,_,g,j,f,l⟩ := k
  obtain ⟨_,_,_,_,_,a,b,_⟩ := f
  have c := b.2.count
  simp only [coast] at c
  refine ⟨c,Nat.lt_trans h.forward (Nat.lt_trans g j),?_,l⟩
  rw [←a,now,now,b.1]
  dsimp only [coast]
  omega

theorem speedRear (z y : Edge) (u r : Nat) :
    let a := site r (rear z y u r)
    let b := site (r+1) (rear z y u (r+1))
    b-a=1 ∨ b-a= -1 := by
  dsimp only [site,rear]
  omega

theorem During.separate (h : x.lag<z.port.pose.lag) : ¬During d w x z := by
  intro r
  induction r with
  | current k _ _ f =>
    have a := k.path.1
    have b := (crosses.mp f).1
    unfold rear at b
    omega
  | next k _ ih =>
    obtain ⟨_,l⟩ := driven.mp k
    exact ih (Nat.lt_of_lt_of_le h l.path.1)

end Rule30.ForwardJoin
