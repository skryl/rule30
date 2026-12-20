import Rule30.SelectorPins
import Rule30.HiddenTileFirCore

/-!
The selector can place the computed bit or its complement at
any physical site. At that tick every cell to its west agrees
with a separately specified row, independent of the table and
address. The preparation of that row uses the known arity.
-/
namespace Rule30.Selector
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}
open HiddenTile.Fir (view view_run)

def lastNine (b : Bool) := ((firstTrace true b).take 9).reverse
def signal (e : Bool) := cross (lastNine false) e

theorem same (e b : Bool) :
    cross (lastNine b) (b ^^ e)=signal e := by cases e <;> cases b <;> rfl

theorem nine (h : Running x n (!b).toNat true) (e : Bool) (u : x n=e) :
    steps x 9 n=(b ^^ e) ∧ trace (steps x 9) (n+1) 9=signal e := by
  have f := headTrace h
  rw [show ((!b).toNat==0)=b by cases b <;> rfl] at f
  have z := (Live.split (x:=x) (n:=n) (u:=lastNine b) (a:=(firstTrace true b).drop 9)
    (by rw [lastNine,List.reverse_reverse,List.take_append_drop];exact f)).1
  rw [At,show (lastNine b).length=9 by cases b <;> rfl] at z
  have a : steps x 9 n=(b ^^ e) := by
    change drop (steps x 9) n 0=_
    rw [Repeat.before,z]
    have l : ∀j<1,drop x n j=e.toNat.testBit j := by
      intro j q
      rw [show j=0 by omega,drop,Nat.add_zero,u]
      cases e <;> rfl
    have v := fillLocalMany l (lastNine b) 0 (by decide)
    rw [Repeat.many_ok] at v
    refine v.trans ?_
    cases e <;> cases b <;> decide +kernel
  exact ⟨a,by rw [Profile.one,a,z,same]⟩

def adapter (e : Bool) (s : Tape) := Rec.concat (fun _ => e) 1 (Repeat.unscan (signal e) s)

theorem deliver (f : Table k) (z : Address k) (e : Bool) (s : Tape) :
    let x := steps (seed f z (adapter e s)) (time k)
    x (boundary k)=(f z ^^ e) ∧ drop x (boundary k+1)=s := by
  obtain ⟨h,u⟩ := port f z (adapter e s)
  obtain ⟨b,t⟩ := nine h e (congrFun u 0)
  dsimp only
  rw [time,steps_add]
  refine ⟨b,?_⟩
  rw [Repeat.before,t,Rec.split,u,adapter,Rec.tail,Repeat.packed]

def west (j : Int) (y : Row) : Tape := fun m => y (j-1-↑m)
def origin (k : Nat) (j : Int) := ↑(time k)-↑(boundary k)-j

def install (f : Table k) (z : Address k) (e : Bool) (j : Int) (y : Row) :=
  view (RingScan.row (seed f z (adapter e (west j y)))) (origin k j)

theorem contact (f : Table k) (z : Address k) (e : Bool) (j : Int) (y : Row) :
    let x := run (install f z e j y) (time k)
    x j=(f z ^^ e) ∧ ∀i,i<j → x i=y i := by
  obtain ⟨a,h⟩ := deliver f z e (west j y)
  dsimp only
  rw [install,view_run]
  constructor
  · rw [HiddenTile.Fir.view,origin,Int.sub_add_cancel]
    exact (Machine.ordinary _ _ _).trans a
  intro i l
  let m := (j-1-i).toNat
  have v := congrFun h m
  rw [west,show j-1-↑m=i by unfold m;omega] at v
  rw [HiddenTile.Fir.view,show origin k j+i=↑(time k)-↑(boundary k+1+m:Nat) by unfold origin m;omega]
  exact (Machine.ordinary _ _ _).trans v

end Rule30.Selector
