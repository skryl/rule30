import Rule30.TrackSpoolSecondSelect
import Rule30.TrackSpoolClearCode

/-!
A vertical two-tick alarm on the same stock as the two interacting
turns. At offset 15 the final panel contains another copy of the
second phase. Align it with site -5. Five steps later site zero has
that bit, immediately preceded by a low in all three cases.
-/
namespace Rule30.TrackSpool.Bell
open HiddenTile.Ivy.Fifo (Word)
open Second
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

def edge (z : Int) (r m : Nat) := z-↑(span r*m:Nat)+20
def pin (z : Int) (r m : Nat) := edge z r m-15
def exampleRow (u : Count) (i : Int) := ((panel u)[(10-i).toNat]?).getD false
def low (x : Row) (t : Nat) := run x t 0=false ∧ run x (t+1) 0=false
def rings (x : Row) := ∃ t,low x t

variable {x : Row} {s r m d e : Nat} {z : Int} {bs : Word} {u : Count}

theorem finish (h : Live x s z u r bs) (ne : bs≠[]) (a : 0<r) (j : Nat) (l : j<20) :
    (panel (u.finish bs))[j]?=some (Cross.raw x s (edge z r bs.length-↑j)) := by
  induction bs generalizing z u with
  | nil => contradiction
  | cons b bs ih =>
    by_cases v : bs=[]
    · subst bs
      have w := stripe (parts h).2.2 (show r-1<r by omega) l
      rw [Count.finish,Count.finish,List.length_cons,List.length_nil,edge,
        show z-↑(span r*(0+1):Nat)+20-↑j=post z r-↑(20*(r-1)+j:Nat) by
          rw [show span r*(0+1)=span r from Nat.mul_one _]
          unfold span post Second.origin Second.width;omega]
      exact w
    rw [Count.finish,List.length_cons,edge,Nat.mul_succ,Int.natCast_add,
      show z-(↑(span r*bs.length:Nat)+↑(span r:Nat))+20=edge (lower z r) r bs.length by
        unfold lower edge;omega]
    exact ih (pass h).1 v

theorem copy (h : Live x s z u r bs) (ne : bs≠[]) (a : 0<r) :
    Cross.raw x s (pin z r bs.length)=(u.finish bs).clear := by
  have p : ∀ v : Count,(panel v)[15]?=some v.clear := by
    intro v;cases v <;> decide +kernel
  have g := finish h ne a 15 (by decide)
  rw [p] at g
  exact (Option.some.inj g).symm

theorem sample (u : Count) : run (exampleRow u) 4 0=false ∧ run (exampleRow u) 5 0=u.clear := by
  cases u <;> decide +kernel

theorem issue (h : Live x s z u r bs) (ne : bs≠[]) (a : 0<r)
    (place : pin z r bs.length+↑s= -5) :
    run x (s+4) 0=false ∧ run x (s+5) 0=(u.finish bs).clear := by
  have f (i : Int) (l : -6<i) (b : i≤5) : run x s i=exampleRow (u.finish bs) i := by
    have g := finish h ne a (10-i).toNat (by omega)
    rw [Cross.raw,show edge z r bs.length-↑(10-i).toNat+↑s=i by
      unfold pin at place;omega] at g
    rw [exampleRow,g];rfl
  rw [run_add,run_add x s 5,Lanes.inside f 4 0 (by decide) (by decide),
    Lanes.inside f 5 0 (by decide) (by decide)]
  exact sample _

theorem quiet (z : Int) (t : Nat) : ¬low (Pulse.base z) t := by
  simp only [low,Pulse.travel,Pulse.base,decide_eq_false_iff_not]
  omega

end Rule30.TrackSpool.Bell
