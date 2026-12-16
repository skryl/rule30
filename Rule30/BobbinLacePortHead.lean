import Rule30.BobbinLacePortTrace

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
open HiddenTile.Ivy.Fifo (Word line)
open Watched (alarm)
open Watched.Control Watched.Control.Motion
open Duet (Map first second compute select)
open Duet.Sync (ticks pad machine)
open Twelve.Guard (deadline)
set_option maxRecDepth 5200
set_option maxHeartbeats 1300000
set_option Elab.async false

/-! Both live registers at every map boundary. The positions
depend on the installed size and step number alone. -/
def rail (u : Pairs) (j : Nat) : Int :=
  ↑(Duet.Sync.pad (full u).length+1056*((full u).length-j))

def q (u : Pairs) (z k : Nat) :=
  run (board u z) (ticks (k+1)) (rail u (k+1)+4)
def r (u : Pairs) (z k : Nat) :=
  run (board u z) (ticks (k+1)) (rail u (k+1)+36)

variable (u : Pairs) (z : Nat)

theorem atStep (k : Nat) (f g : Script)
    (h : full u=f++g) (l : f.length=k+1) :
    q u z k=first (compute f 0) ∧ r u z k=second (compute f 0) := by
  have e := Duet.Sync.site f g 0 z []
  have d : (full u).length-(k+1)=g.length := by
    rw [h,List.length_append,l];omega
  rw [q,r,rail,d,board,h,←l]
  exact e.2.2

theorem cut (f : Script) (i : Reg) (k : Nat) (x : Bool)
    (e : (emit f i)[k]?=some x) :
    ∃ p v,f=p++v ∧ p.length=k+1 ∧ first (compute p i)=x := by
  induction f generalizing i k with
  | nil => simp [emit] at e
  | cons a f ih =>
    cases k with
    | zero =>
      rw [emit,List.getElem?_cons_zero,Option.some.injEq] at e
      exact ⟨[a],f,rfl,rfl,e⟩
    | succ k =>
      rw [emit,List.getElem?_cons_succ] at e
      obtain ⟨p,v,h,l,d⟩ := ih _ _ e
      exact ⟨a::p,v,by rw [h];rfl,by rw [List.length_cons,l],d⟩

theorem seen (k : Nat) (x : Bool)
    (e : (stream u ++ printed (code u) ++ zeros u)[k]?=some x) :
    q u z k=x := by
  rw [←allBits u 0] at e
  obtain ⟨p,v,h,l,d⟩ := cut _ _ _ _ e
  have a : full u=p++(v++[Duet.send accept]) := by
    rw [full,select,h,List.append_assoc]
  exact (atStep u z _ p _ a l).1.trans d

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
