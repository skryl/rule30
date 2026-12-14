import Rule30.WatchHeadWalkLoad
import Rule30.WatchHeadEquityRun
import Rule30.Quad.GliderCone

/-!
One fixed source. The 11 cells at 0 through 10 are followed by
a periodic 10-cell word. After 24 ticks this entire half-line
returns at displacement 24. At every handoff there is an ordinary
unrestricted Rule 30 row, including all cells below the gate.
-/
namespace Rule30.HeadWalk
open Packet (Has agree evolve)
open Ruler (frame same)
open HeadRates (shift)
open HeadContact (Train)
open HeadEquity (cross)
open Quad.Glider (after)

def tail : Row := fun j => (0x3a0:Nat).testBit ((j-11)%10).toNat

def base : Row := fun j => if j<0 then false else
  if j<11 then (0x1b9:Nat).testBit j.toNat else tail j

def head : Nat := 0x141d0741d0741d01b9

theorem periodic (j : Int) : tail (j+10)=tail j := by
  rw [tail,tail,show (j+10-11)%10=(j-11)%10 by omega]

theorem high (j : Int) (a : 11≤j) : base j=tail j := by
  rw [base,if_neg (by omega),if_neg (by omega)]

theorem prefix_bits : Has base 0 69 head := by
  have h : ∀ j : Fin 69,head.testBit j.val=base (0+↑j.val) := by decide +kernel
  exact fun i hi => h ⟨i,hi⟩

theorem returns : ∀ j≥0,frame base 24 j=base j := by
  have g : Has (frame base 24) 0 21 head :=
    (after prefix_bits 24 (m:=21) (by decide)).replace (Nat.le_refl _) (by decide +kernel)
  have r (j : Int) (a : 11≤j) : base (j+10)=base j := by
    rw [high _ (by omega),high _ a,periodic]
  have f (j : Int) (a : 11≤j) : frame base 24 (j+10)=frame base 24 j := by
    have t := same (x:=shift base 10) (y:=base) r 24 j a
    rw [cross,shift] at t
    rw [frame,show j+10+↑(24:Nat)=j+(10+↑(24:Nat)) by omega]
    exact t
  intro j hj
  have move (i : Nat) : frame base 24 (↑i)=base (↑i) := by
    induction i using Nat.strongRecOn with
    | ind i h =>
      by_cases b : i<21
      · have e := (g i b).symm.trans (prefix_bits i (by omega))
        rwa [Int.zero_add] at e
      rw [show (↑i:Int)=↑(i-10:Nat)+10 by omega,f _ (by omega),r _ (by omega)]
      exact h _ (by omega)
  have z := move j.toNat
  rwa [show (↑j.toNat:Int)=j by omega] at z

def train : Train where
  seed := base
  site := 0
  period := 24
  active := by decide
  start := ⟨by decide,fun j h => by rw [base,if_pos h]⟩
  ready := returns

def source (n : Nat) := train.phase (n+1)

structure Machine (x : Row) (t n : Nat) : Prop where
  row : shift x t=source n

variable {x : Row} {t n : Nat}

theorem initially (n : Nat) : Machine (source n) 0 n := by
  constructor;funext j;simp [shift]

theorem advance (n : Nat) : source (n+1)=frame (source n) 24 := by
  rw [source,source,Train.phase_add,Nat.mul_one];rfl

theorem Machine.step (h : Machine x t n) : Machine (run x 24) (t+24) (n+1) := by
  constructor
  rw [advance,←h.row,cross,Int.natCast_add]

theorem Machine.forever (h : Machine x t n) (l : Nat) :
    Machine (run x (24*l)) (t+24*l) (n+l) := by
  induction l with
  | zero => simpa [run] using h
  | succ l ih =>
    rw [Nat.mul_succ,run_add,←Nat.add_assoc t,←Nat.add_assoc n]
    exact ih.step

theorem Machine.high (h : Machine x t n) (i : Int) (a : 0≤i) :
    x (i+↑t)=base i := by
  change shift x t i=_
  rw [h.row,source,Train.reset _ _ i (show train.site≤i from a)]
  rfl

private theorem edge (v : Row) (a : Int) (e : Center.Edge v a)
    (k : Nat) (h : shift x t=frame v k) :
    Center.Edge x (a-2*↑k+↑t) := by
  have g := e.after k
  have w (j : Int) : x (j+↑t)=run v k (j+↑k) := congrFun h j
  constructor
  · rw [w,show a-2*↑k+↑k=a-↑k by omega]
    exact g.1
  intro i hi
  rw [←Int.sub_add_cancel i (t:Int),w]
  exact g.2 _ (by omega)

theorem Machine.low (h : Machine x t n) : Center.Edge x (↑t-48*(↑n+1)) := by
  have g := edge base 0 train.start (24*(n+1)) (t:=t) (x:=x) h.row
  rwa [show 0-2*↑(24*(n+1):Nat)+(t:Int)=(t:Int)-48*(↑n+1) by omega] at g

theorem exteriors (n : Nat) (i : Int) :
    (i< -48*(↑n+1) → source n i=false) ∧ (11≤i → source n i=tail i) := by
  constructor
  · intro a;exact (initially n).low.2 i (by omega)
  intro a
  simpa using ((initially n).high i (by omega)).trans (high i a)

end Rule30.HeadWalk
