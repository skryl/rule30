import Rule30.BobbinWheelSpin

/-! A four-trit group supplies one target Z on every sweep. Its
slot cycles from the third to the second to the first. A following
slot supplies space for the right side of the test. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Wheel
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
open Alphabet (Mark Page atom enc)
open Tally (Index total marked clean patch)
set_option Elab.async false


def group : Tape := [0,1,2,0]
def scale (n : Nat) := n+n/3+12
def guide (n : Nat) := (n/3+3)*(2-n%3)
def site (n b k : Nat) := 5*(b+guide n+n/3+k)+3

theorem length (n : Nat) : (layer group n).length=5*scale n := by
  have h := tripleWidth 0 n
  rw [show group=0::(others 0++[0]) from rfl,layerCons,layerAppend,layerCons]
  rw [List.length_append,List.length_append,List.length_append,show layer [] n=[] from rfl,
    List.length_nil,slotWidth,show (0:Digit).val=0 from rfl,Nat.zero_add] at *
  unfold scale
  omega

theorem lower (n : Nat) : n/3<scale n := by unfold scale;omega

theorem zeroStage (r : Nat) : slot 2 (3*r)=Tally.center r := by
  rw [slot,show clock (3*r)=0 from Fin.ext (show 3*r%3=0 by omega),show 3*r/3=r by omega]
  rfl

theorem split (n : Nat) :
    ∃u v,u.length=5*guide n ∧
      layer group n=u++(Tally.center (n/3)++(copies Y (n/3)++v)) := by
  let r := n/3
  have l : n=3*r ∨ n=3*r+1 ∨ n=3*r+2 := by unfold r;omega
  have begins (d : Digit) (s : Nat) (t : Tape) :
      ∃v,layer (d::t) s=copies Y (s/3)++v := by
    rw [layerCons,slot,List.append_assoc]
    exact ⟨_,rfl⟩
  rcases l with g|g|g
  · rw [g]
    obtain ⟨v,z⟩ := begins 0 (3*r) []
    refine ⟨slot 0 (3*r)++slot 1 (3*r),v,?_,?_⟩
    · rw [List.length_append,Tally.startLength,Tally.startLength,guide,show 3*r%3=0 by omega]
      omega
    rw [group,layerCons,layerCons,layerCons,z,zeroStage,show 3*r/3=r by omega,List.append_assoc]
  · rw [g]
    obtain ⟨v,z⟩ := begins 2 (3*r+1) [0]
    refine ⟨slot 0 (3*r+1),v,?_,?_⟩
    · rw [slotWidth,guide,show (3*r+1)%3=1 by omega,show (0:Digit).val=0 from rfl]
      omega
    rw [group,layerCons,layerCons,z,(Tally.middle r).1,show (3*r+1)/3=r by omega]
  rw [g]
  obtain ⟨v,z⟩ := begins 1 (3*r+2) [2,0]
  refine ⟨[],v,?_,?_⟩
  · rw [List.length_nil,guide,show (3*r+2)%3=2 by omega]
    omega
  rw [group,layerCons,z,(Tally.middle r).2,show (3*r+2)/3=r by omega,List.nil_append]

variable {u : Word} {n b m k : Nat}

theorem probe (h : u.length=5*(b+m)) (l : m≤n/3) (t : k≤n/3) (v : Word) :
    (u++(layer group n++v))[site n b k]?=some (decide (m=k)) := by
  obtain ⟨p,q,z,g⟩ := split n
  have x : (u++p).length=5*(b+guide n+m) := by rw [List.length_append,h,z];omega
  rw [g,List.append_assoc p,List.append_assoc (Tally.center _),List.append_assoc (copies Y _),
    ←List.append_assoc u]
  exact Tally.locate x l t _


end Rule30.ForwardLoom.Bobbin.Trit.Wheel
