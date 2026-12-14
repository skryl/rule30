import Rule30.WatchHeadEquityRead

/-!
The first 21 ticks of a visit. Two initially empty rays receive
complementary bits on tick 20. On tick 21 both are empty again
and the test is available at a third cell. Changing the written
one alone affects a neighbour on that same tick.
-/
namespace Rule30.HeadEquity
open Ruler (frame add)
open Quad.Glider
open Quad.Glider.Tally (Pending Stream)
open Packet (Has agree evolve)

def bits (z : Bool) : Nat := if z then 0x24c else 0x1542
def selected (j : Int) (z : Bool) := if z then j-17 else j-9

structure PairWrite (x : Row) (j : Int) (z : Bool) : Prop where
  u : x (j-17)=z
  v : x (j-9)=(!z)
  clear : frame x 1 (j-17)=false ∧ frame x 1 (j-9)=false

structure Action (x : Row) (j : Int) (z : Bool) : Prop where
  original : x (j-17)=false ∧ x (j-9)=false
  control : frame x 2 (j-3)=z
  output : PairWrite (frame x 20) j z
  reply : frame x 21 (j-11)=z
  effect : frame (frame x 20) 1 (selected j z-2)=z ∧
    frame (Tally.flip (frame x 20) (selected j z)) 1 (selected j z-2)=(!z)

variable {x : Row} {j : Int} {n : Nat} {u v z : Bool} {w : Stream}
variable {s : State} {p : Tape}

theorem fragment {a b : Nat} (h : Has x (j-2524) 2518 a)
    (e : agree 13 (a>>>2505) b=true) : Has x (j-19) 13 b := by
  refine Has.replace (a:=a>>>2505) ?_ (Nat.le_refl _) e
  intro i hi
  rw [Nat.testBit_shiftRight,h (2505+i) (by omega)]
  congr 1;omega

theorem original (h : Pending x j n w) (a : w 0=.probe u v) :
    x (j-17)=false ∧ x (j-9)=false := by
  have b := h.bank 0
  rw [a,show Tally.slot j 0=j-2524 by unfold Tally.slot;omega] at b
  have f := fragment (b:=0xab9) (a:=Tally.tile (.probe u v) 0)
    (x:=x) (j:=j) (fun i hi => b i (by omega))
    (by cases u <;> cases v <;> decide +kernel)
  rw [show j-17=j-19+↑(2:Nat) by omega,show j-9=j-19+↑(10:Nat) by omega,
    ←f 2 (by decide),←f 10 (by decide)]
  decide

theorem writeBits (h : Pending x j n w) (a : w 0=.probe u v) :
    Has (frame x 20) (j-19) 13 (bits (n==0)) := by
  cases n with
  | zero =>
    have f := h.arrive a
    rw [Nat.mul_zero,Ruler.origin] at f
    exact fragment (after f 20 (m:=2518) (by change 2518+2*20≤2562;decide))
      (by cases u <;> cases v <;> decide +kernel)
  | succ n =>
    have b := h.wait (t:=20) (by omega) 0
    rw [a,show Tally.slot j 0=j-2524 by unfold Tally.slot;omega] at b
    rw [show (n+1==0)=false by simp]
    exact fragment (a:=Tally.tile (.probe u v) 20) (fun i hi => b i (by omega))
      (by cases u <;> cases v <;> decide +kernel)

theorem two (h : Has x (j-19) 13 (bits z)) :
    PairWrite x j z ∧ frame x 1 (j-11)=z := by
  have g := after h 1 (m:=11) (by decide)
  rw [show j-11=j-19+↑(8:Nat) by omega,←g 8 (by decide)]
  refine ⟨⟨?_,?_,?_⟩,by cases z <;> decide +kernel⟩
  · rw [show j-17=j-19+↑(2:Nat) by omega,←h 2 (by decide)]
    cases z <;> decide
  · rw [show j-9=j-19+↑(10:Nat) by omega,←h 10 (by decide)]
    cases z <;> decide
  rw [show j-17=j-19+↑(2:Nat) by omega,show j-9=j-19+↑(10:Nat) by omega,
    ←g 2 (by decide),←g 10 (by decide)]
  cases z <;> decide

theorem sensitive (h : Has x (j-19) 13 (bits z)) :
    frame x 1 (selected j z-2)=z ∧ frame (Tally.flip x (selected j z)) 1 (selected j z-2)=(!z) := by
  let i := if z then 2 else 10
  have b := after (Tally.flipped h i) 1 (m:=11) (by decide)
  have a := after h 1 (m:=11) (by decide)
  have u : 2≤i ∧ i≤10 := by cases z <;> simp [i]
  rw [show selected j z=j-19+↑i by cases z <;> simp [selected,i] <;> omega,
    show j-19+↑i-2=j-19+↑(i-2:Nat) by omega,←a (i-2) (by omega),←b (i-2) (by omega)]
  cases z <;> decide +kernel

theorem action (h : Pending x j n w) (a : w 0=.probe u v) :
    Action x j (n==0) := by
  have b := writeBits h a
  refine ⟨original h a,(h.zero a).1,(two b).1,?_,sensitive b⟩
  rw [show 21=20+1 by decide,add]
  exact (two b).2

theorem Engine.act (h : Engine x n p s) :
    Action (HeadRates.shift x s.time) (edge s.r) s.zero := by
  have e : s.zero=(s.gap==0) := by
    rw [State.zero,Bool.eq_iff_iff,decide_eq_true_iff,beq_iff_eq]
    have := h.valid.order
    unfold State.gap;omega
  rw [e]
  exact action h.low (first _ _).1

end Rule30.HeadEquity
