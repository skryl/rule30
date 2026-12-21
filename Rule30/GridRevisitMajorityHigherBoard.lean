import Rule30.GridRevisitMajorityHigherAdder
import Rule30.GridRevisitMajorityHigherRipple
import Rule30.SelectorWeightedBinary
import Rule30.BobbinRelayRecPhysical
import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixedPower

/-!
A finite board with independent bare input sites. The single weighted launch forms a count without looking at the assignment. The delayed call reaches the same clock panel for every input of the given arity.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Board
open Field.Crystal Digit
open Rule30.Selector.Weighted (seed cut ticks site total)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane

structure Layout where
  size : Nat
  code : Nat

variable {w : List Nat} {q : Which} {a : Tape} {z : Layout} {j : Nat}

def attach (z : Layout) (q : Which) :=
  Digit.load q (Rec.concat z.code.testBit z.size empty)

def init (z : Layout) (q : Which) (w : List Nat) (a : Tape) :=
  seed w a (Reset.setup (attach z q))

def origin (w : List Nat) (q : Which) := cut w+Digit.width q
def date (w : List Nat) (q : Which) := ticks w+Digit.delay q
def count (w : List Nat) (a : Tape) := total w a/4
def marker (w : List Nat) (a : Tape) (q : Which) := Digit.bit q (total w a)

def base (w : List Nat) (a : Tape) (q : Which) := date w q+48*count w a

def clip (z : Layout) (q : Which) (w : List Nat) (a : Tape) :=
  Rec.concat (init z q w a) (origin w q+z.size) empty

def board (z : Layout) (q : Which) (w : List Nat) (a : Tape) :=
  RingScan.row (clip z q w a)

theorem extent (w : List Nat) (q : Which) :
    origin w q=754+534*w.length+152*w.sum+Digit.width q ∧
    date w q=484+360*w.length+96*w.sum+Digit.delay q := by
  rw [origin,date,(Selector.Weighted.schedule w).1,(Selector.Weighted.schedule w).2]
  exact ⟨rfl,rfl⟩

theorem range (w : List Nat) (q : Which) : 2≤origin w q := by
  rw [(extent w q).1];omega

theorem inside (z : Layout) (q : Which) (w : List Nat) (a : Tape) (p : Int)
    (hp : -↑(origin w q+z.size:Nat)<p) :
    board z q w a p=Selector.Weighted.board w a (attach z q) p := by
  have l := range w q
  simp only [board,Selector.Weighted.board,RingScan.row,clip,Rec.concat,init,
    if_pos (show (-p).toNat < origin w q+z.size by omega)]

theorem outside (z : Layout) (q : Which) (w : List Nat) (a : Tape) (p : Int)
    (hp : p≤ -↑(origin w q+z.size:Nat) ∨ 0<p) : board z q w a p=false := by
  unfold board RingScan.row
  split
  · rfl
  rw [clip,Rec.concat,if_neg (by omega)]
  rfl

theorem inRange (z : Layout) (q : Which) (w : List Nat) (hj : j<w.length) :
    -↑(origin w q+z.size:Nat)<site w j := by
  have k := (Selector.Weighted.contained w hj).1
  unfold origin
  omega

theorem literal (z : Layout) (q : Which) (w : List Nat) (a : Tape) (hj : j<w.length) :
    board z q w a (site w j)=a j := by
  rw [inside _ _ _ _ _ (inRange z q w hj),Selector.Weighted.raw w a _ hj]

theorem single (z : Layout) (q : Which) (w : List Nat) (a : Tape) (hj : j<w.length)
    (b : Bool) (p : Int) :
    board z q w (fun k => if k=j then b else a k) p=
      if p=site w j then b else board z q w a p := by
  by_cases e : -↑(origin w q+z.size:Nat)<p
  · rw [inside _ _ _ _ _ e,inside _ _ _ a _ e]
    exact Selector.Weighted.single w a _ hj b p
  have g := inRange z q w hj
  rw [outside _ _ _ _ _ (Or.inl (by omega)),outside _ _ _ a _ (Or.inl (by omega)),
    if_neg (by omega)]

theorem launch (z : Layout) (q : Which) (w : List Nat) (a : Tape) :
    let x := steps (clip z q w a) (date w q)
    live x (origin w q) (count w a) (marker w a q) ∧
    Window x (origin w q) z.size z.code.testBit := by
  obtain ⟨e,u⟩ := Selector.Weighted.prepared w a (attach z q)
  obtain ⟨h,f⟩ := Digit.launch (by rw [(Selector.Weighted.schedule w).1];omega : 2≤cut w)
    (q:=q) (i:=total w a) (s:=Rec.concat z.code.testBit z.size empty) e u
  rw [←steps_add] at h f
  have k : ∀j<origin w q+z.size,init z q w a j=clip z q w a j :=
    fun j hj => (if_pos hj).symm
  have g := Machine.Fixed.tickSame k (date w q)
  refine ⟨Race.Guard.agree (range w q) h (fun j hj => g _ (by omega)),?_⟩
  intro j hj
  rw [←g _ (by omega)]
  change drop (steps (init z q w a) (date w q)) (origin w q) j=_
  unfold init date origin
  rw [f,Rec.concat,if_pos hj]

theorem tap {x : Tape} {t n : Nat} {b : Bool} (e : steps x t n=b) :
    Rule30.run (RingScan.row x) t (↑t-↑n)=b := by
  rw [←run_eq] at e
  simpa only [atTime,Cascade.frame,Int.zero_add] using e

theorem edited {x : Tape} {t n s j : Nat} {b v : Bool}
    (e : steps (RingScan.replace (steps x t) n v) s j=b) :
    Rule30.run (Rec.trial (RingScan.row x) t (↑t-↑n) v) s (↑(t+s:Nat)-↑j)=b := by
  have r := Rec.placed x n t v (t+s) j (by omega)
  rw [show t+s-t=s by omega,run_eq,Rec.edited,run_eq] at r
  exact r.symm.trans e

end Higher.Board

end Rule30.Grid.Revisit.Majority
