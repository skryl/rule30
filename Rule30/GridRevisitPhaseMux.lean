import Rule30.GridRevisitPhaseSample
import Rule30.HiddenFollowPhaseProduct

/-!
Two pairs implement a selectable constraint. Neither pair's AND
is evaluated by the installer. A fixed-date three-bit observation
gives the conjunction of all selected bits and a nonlinear gate
on a separately loaded two-bit operand.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Mux
open HiddenTile HiddenFollow.Phase
open Ruler (frame)

structure Slot where
  select : Bool
  zero : Bool
  one : Bool
  deriving DecidableEq, Repr

def Slot.read (s : Slot) := if s.select then s.one else s.zero

def pairs : List Slot → List (Bool × Bool)
  | [] => []
  | s::ss => (!s.select,s.zero)::(s.select,s.one)::pairs ss

def passed (ss : List Slot) := ss.all Slot.read

def binary (f : Bool → Bool → Bool) (u : List (Bool × Bool)) :=
  u.map (fun (a,b) => Slot.mk a (f false b) (f true b))

def origin (n : Nat) : Int := 2822*↑n-1
def endRay (n : Nat) : Int := -8650*↑n-1
def date (n : Nat) := 8650*n+7
def preload (n a : Nat) := spin (value (a+n)) (156*n)

theorem length (ss : List Slot) : (pairs ss).length=2*ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [pairs,List.length_cons,List.length_cons,ih,List.length_cons];omega

theorem total (ss : List Slot) :
    dot (pairs ss)≤ss.length ∧ decide (dot (pairs ss)=ss.length)=passed ss := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    have q : ((!s.select && s.zero).toNat+(s.select && s.one).toNat)=s.read.toNat := by
      obtain ⟨a,b,c⟩ := s
      cases a <;> cases b <;> cases c <;> rfl
    rw [pairs,dot,dot,←Nat.add_assoc,q,List.length_cons]
    rw [passed,List.all_cons,←show passed ss=ss.all Slot.read by rfl,←ih.2]
    cases b : s.read <;> simp <;> omega

theorem relation (f : Bool → Bool → Bool) (u : List (Bool × Bool)) :
    passed (binary f u)=u.all (fun (a,b) => f a b) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    obtain ⟨a,b⟩ := x
    cases a <;> simp [passed,binary,Slot.read] at ih ⊢ <;> rw [ih]

theorem location (ss : List Slot) :
    origin ss.length-5736*↑(pairs ss).length=endRay ss.length := by
  rw [length];unfold origin endRay;omega

variable {x : Row} {ss : List Slot} {a : Nat}

theorem report (v : Installed x (origin ss.length) (pairs ss))
    (h : Strip x (endRay ss.length-6) 6 (preload ss.length a)) :
    run x (date ss.length) 0=(passed ss ^^ (hi (value a) && lo (value a))) ∧
    run x (date ss.length) 1=(passed ss ^^ hi (value a)) ∧
    run x (date ss.length) 2=lo (value a) := by
  obtain ⟨t,e,g,p⟩ := v.product
  rw [location] at g p
  rw [length,show 4342*(2*ss.length)=8684*ss.length by omega] at e
  rw [length,show 78*(2*ss.length)=156*ss.length by omega] at g
  have z := (threshold (a:=a+ss.length) h g e (total ss).1 p).2
  rw [(total ss).2,show value (a+ss.length+259*ss.length)=value a by
    apply Fin.ext;change (a+ss.length+259*ss.length)%4=a%4;omega] at z
  rw [Out,frame,frame,frame,show endRay ss.length-6+↑(8650*ss.length+7:Nat)=0 by
    unfold endRay;omega,show endRay ss.length-5+↑(8650*ss.length+7:Nat)=1 by
    unfold endRay;omega,show endRay ss.length-4+↑(8650*ss.length+7:Nat)=2 by
    unfold endRay;omega] at z
  exact z

end Rule30.Grid.Revisit.PhaseCounter.Mux
