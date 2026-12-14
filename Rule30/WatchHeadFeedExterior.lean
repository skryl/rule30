import Rule30.WatchHeadFeedChoice

/-!
Both outward words are fixed. The left period contains 69 stations
and takes 639354 cells. The right period is the 372-cell hidden
blank record. Only the finite interval between these words varies.
-/
namespace Rule30.HeadFeed
open HeadScale (Input start)
open Quad.Glider.Choice (Pair Tape road lane loop site program)
open Quad.Hidden (bank blank)

def left (i : Int) := road loop 0 i
def right := bank blank

def pad (c : Input) := 6*(arrival c%46)
def anchor (c : Input) := outlet c+9266*↑(pad c)
def bottom (c : Input) (w : List Pair) := site (outlet c) (arrival c+w.length)
def blocks (c : Input) (w : List Pair) := (pad c+arrival c+w.length+68)/69
def lower (c : Input) (w : List Pair) := anchor c-639354*↑(blocks c w)
def higher (c : Input) := (start c.u:Int)+372*↑(8*HeadRates.size c.state.a c.p:Nat)

theorem left_period (j : Int) (h : j<0) : left (j-639354)=left j := by
  let i := (-1-j).toNat/9266
  have p : (-1-(j-639354)).toNat/9266=i+69 := by unfold i;omega
  rw [left,left,road,road,p,show loop (i+69)=loop i by
    unfold loop;rw [show (i+69)%3=i%3 by omega]]
  rw [show j-639354-site 0 (i+69)=j-site 0 i by unfold site;omega]
  exact Quad.Glider.Choice.lane_eq _ _ (by omega)

theorem right_period (j : Int) : right (j+372)=right j := Quad.Hidden.periodic _

variable (c : Input) (w : List Pair)

theorem phase :
    pad c%3=0 ∧ (42*pad c+arrival c)%46=0 := by
  have a := (place c).2.2
  unfold pad
  omega

theorem tail (order : c.low≤c.high) :
    ∀ k<bottom c w,initial c w k=left (k-anchor c) := by
  let y := fun k => left (k-anchor c)
  have h := backward (machine c (program w) order).tape
  have u : Tape y (anchor c) 0 loop := Tape.of_road (by intro k _;rfl)
  have a := h.more w.length
  have b := (u.more (pad c+arrival c)).more w.length
  have p := phase c
  have e : Quad.Glider.Choice.drop (Quad.Glider.Choice.drop (program w) (arrival c)) w.length=
      Quad.Glider.Choice.drop (Quad.Glider.Choice.drop loop (pad c+arrival c)) w.length := by
    funext i
    unfold Quad.Glider.Choice.drop
    rw [program,dif_neg (by omega)]
    unfold loop
    rw [show (pad c+arrival c+(w.length+i))%3=(arrival c+(w.length+i))%3 by omega]
  rw [e] at a
  have g := b.align (u:=0+41*arrival c+42*w.length) (by omega)
  rw [show site (anchor c) (pad c+arrival c)=site (outlet c) (arrival c) by
      unfold site anchor;omega] at g
  intro k hk
  have q : k<site (site (outlet c) (arrival c)) w.length := by unfold bottom site at *;omega
  exact (readTape a k q).trans (readTape g k q).symm

theorem tails (order : c.low≤c.high) (i : Int) :
    (i<lower c w → initial c w i=left (i-lower c w)) ∧
    (higher c≤i → initial c w i=right (i-higher c)) := by
  constructor
  · intro hi
    have h : lower c w ≤ bottom c w := by unfold lower anchor blocks bottom site;omega
    rw [tail c w order _ (by omega)]
    have eq (k : Int) (hk : k<0) (n : Nat) : left (k-639354*↑n)=left k := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show k-639354*↑(n+1:Nat)=k-639354*↑n-639354 by omega,
          left_period _ (by omega),ih]
    rw [show i-anchor c=i-lower c w-639354*↑(blocks c w) by unfold lower;omega,
      eq _ (by omega)]
  intro hi
  have g := c.geometry
  have h : c.floor≤i := by unfold Input.base at g;unfold higher at hi;omega
  rw [initial,engine,keep c _ _ h]
  have a := c.exteriors.2.1 (i-↑(start c.u)) (by unfold higher at hi;omega)
  rw [Int.sub_add_cancel] at a
  have eq (k : Int) (n : Nat) : right (k+372*↑n)=right k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show k+372*↑(n+1:Nat)=k+372*↑n+372 by omega,right_period,ih]
  rw [a]
  exact (congrArg right (show i-↑(start c.u)=i-higher c+372*↑(8*HeadRates.size c.state.a c.p:Nat)
    by unfold higher;omega)).trans (eq _ _)

end Rule30.HeadFeed
