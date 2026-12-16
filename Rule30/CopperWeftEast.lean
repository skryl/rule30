import Rule30.CopperWeftCone

/-! A common initial segment of operations fixes all sufficiently high controller sites. A sequence of swaps has an unmodified controller. -/
namespace Rule30.Copper.Weft
open ForwardLoom.Switch
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
set_option Elab.async false

variable {x y : Row} {a m : Int} {n : Nat}

theorem higherGuide (h : Upper a x) (g : Upper a y) (u : Above x y m)
    (t : Nat) : Above (guide a x t) (guide a y t) (m-↑t) := by
  induction t with
  | zero => simpa only [guide,Int.natCast_zero,Int.sub_zero] using u
  | succ t ih =>
    have f : Above (guide a x (t+1)) (guide a y (t+1)) (a-↑(t+1:Nat)) :=
      fun i b => (h.common _ _ b).trans (g.common _ _ b).symm
    rw [show m-↑(t+1:Nat)=m-↑t-1 by omega]
    apply f.prior
    rw [h.step,g.step]
    exact ih

theorem plainGuide (a : Int) (t : Nat) : guide a (plate a 0) t=plate a t := by
  have g : Upper a (plate a 0) := fun _ _ => rfl
  induction t with
  | zero => rfl
  | succ t ih =>
    have c : Above (guide a (plate a 0) (t+1)) (plate a (t+1)) (a-↑(t+1:Nat)) :=
      fun i b => g.common _ _ b
    apply c.recover (t:=1)
    simp only [run]
    rw [g.step,rotate,ih]

def idle (l : Nat) : Tape := List.replicate l .swap

@[simp] theorem idleSize (l : Nat) : (idle l).length=l := List.length_replicate

theorem idlePlus (l d : Nat) : idle (l+d)=idle l++idle d := by
  induction l with
  | zero => simp [idle]
  | succ l ih =>
    rw [Nat.succ_add,show idle (l+d+1)=.swap::idle (l+d) from List.replicate_succ,
      show idle (l+1)=.swap::idle l from List.replicate_succ,ih,List.cons_append]

theorem idlePlate (n l : Nat) : controller n (idle l)=plate (atSite (front n (idle l))) 0 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [show idle (l+1)=.swap::idle l from List.replicate_succ,cons,controller,ih,plainGuide]
    funext i
    rw [fuse]
    split
    · unfold plate
      exact same (by unfold atSite site;omega)
    simp [key,Op.size];omega

def east (n : Nat) (w : Tape) (k : Nat) := atSite (front n w)-78*↑k

theorem shared (n : Nat) (u : Tape) {v w : Tape} (l : v.length=w.length) :
    Above (controller n (u++v)) (controller n (u++w)) (east n v u.length) := by
  induction u with
  | nil =>
    have e : atSite (front n v)=atSite (front n w) := by rw [front,front,l]
    simp only [east,List.nil_append,List.length_nil,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    intro i g
    rw [calibrated n v i g,e,calibrated n w i (by omega)]
  | cons o u ih =>
    have e : front n (u++w)=front n (u++v) := by simp [front,l]
    have b := calibrated n (u++w)
    rw [e] at b
    have p := higherGuide (calibrated n (u++v)) b ih 78
    intro i g
    simp only [List.cons_append,controller,e,fuse]
    split
    · exact p i (by unfold east at *;rw [List.length_cons] at g;omega)
    rfl

end Rule30.Copper.Weft
