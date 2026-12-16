import Rule30.QueueDialKeysResult

/-! Distinct control points leave distinct retained rows. The only
duplicate intervention is the early pin versus its stored copy.
The stationary alarm still needs just its two original cells. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Keys
open Compass.Pulse (Word)
open QueueVeto
open CyclicScan
open Ruler (frame)

variable (q : Fold.Request)

def start (a : Nat) := 9*(a/2)
def site (a : Nat) := Frontier.edge q.w.length-7*↑(a/2)-9*↑(a%2)
def diagnostic (a : Nat) := trial q (start a) (site q a)
def witness (a t : Nat) := axis q+Frontier.edge q.w.length-
  16*↑(a/2)-9*↑(a%2)+↑t

theorem valid (a : Nat) (l : a≤2*q.w.length) :
    effective q.w q.b (start a) (site q a) := by
  let u := q.w.take (a/2)
  let v := q.w.drop (a/2)
  have r : u.length=a/2 := by simp [u,List.length_take,Nat.min_eq_left (show a/2≤q.w.length by omega)]
  have f : q.w=u++v := (List.take_append_drop _ _).symm
  have y := accumulator q.w q.b u v f
  rw [stage,place,r] at y
  rw [start,site]
  by_cases k : a%2=0
  · simp only [k,Int.ofNat_zero,Int.mul_zero,Int.sub_zero];exact y
  have z : a%2=1 := by omega
  cases e : v with
  | nil =>
    rw [e,List.append_nil] at f
    have := congrArg List.length f
    omega
  | cons p w =>
    rw [e] at f
    have m := operand q.w q.b u w p f
    rw [stage,place,r] at m
    simp only [z,Int.ofNat_one,Int.mul_one]
    exact m

theorem distinct (a b t : Nat) (h : witness q a t=witness q b t) : a=b := by
  unfold witness at h
  omega

variable {q} (h : mounted q)
include h

theorem retain (a t : Nat) (l : a≤2*q.w.length) :
    Rightmost (diagnostic q a (Fold.release q+t))
      (clean q (Fold.release q+t)) (witness q a t) := by
  let r := home q+site q a-↑(Fold.buildAt q+start a)
  have c : start a≤wait q := (valid q a l).1
  have := (timing h).1
  have g := CopperGuard.along (Fold.start Frontier.fixed q)
    (Fold.buildAt q+start a) r (Fold.release q+t) (by omega)
  rw [CopperGuard.altered,show r+↑(Fold.buildAt q+start a)=home q+site q a by unfold r;omega,
    show r+↑(Fold.release q+t)=witness q a t by unfold r site witness start axis at *;omega] at g
  exact g

theorem recover (a b t : Nat) (l : a≤2*q.w.length) (m : b≤2*q.w.length)
    (e : diagnostic q a (Fold.release q+t)=diagnostic q b (Fold.release q+t)) : a=b := by
  have g := retain h a t l
  rw [e] at g
  exact distinct q a b t (g.unique (retain h b t m))

theorem all (a : Nat) (l : a≤2*q.w.length) :
    verdict q (diagnostic q a) (!Fold.result q) :=
  Output.report h (output h (valid q a l))

theorem duplicate (u : Word) (p : Bool) (v : Word) (a : q.w=u++p::v) (t : Nat) :
    trial q (stage u+2) (place q.w u-7) (Fold.release q+t)=
    trial q (stage u) (place q.w u-9) (Fold.release q+t) := by
  have e := stored q.w q.b u v p a
  have f := operand q.w q.b u v p a
  rw [(output h e).later,(output h f).later]
  apply congrArg (fun x => run x t)
  funext i
  by_cases z : i<axis q
  · rw [(output h e).west _ z,(output h f).west _ z]
  have k : -2*↑(gap q)+↑(wait q)≤i-home q := by unfold axis at z;omega
  rw [show i=home q+(i-home q) by omega,pulse h e _ k,pulse h f _ k,twin q.w q.b u v p a]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Keys
