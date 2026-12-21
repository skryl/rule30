import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairHybridOrbit
import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakeWaves

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Exact time-zero wiring. Each instruction has a fixed physical slot,
and any ultimately periodic instruction stream gives an ultimately
periodic western exterior.
-/

namespace Field.Pair.Hybrid
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Prime

variable {x y s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace} {p q : Bits}

def phase : Trace := [Wake.phase 0,Wake.phase 1]
def shifted := history.drop 2
def rot (t : Prime.Tile) := Repeat.manyBits shifted (Prime.bits t)

def literal : List Prime.Tile → Tape → Tape
  | [],s => s
  | t::w,s => Rec.concat (rot t).testBit (Prime.rays t) (literal w s)

theorem earlier (w : List Prime.Tile) (s t : Tape) (i : Nat) (l : i<Prime.span w) :
    literal w s i=literal w t i := by
  induction w generalizing i with
  | nil => simp [Prime.span] at l
  | cons a w ih =>
    rw [literal,literal,Rec.concat,Rec.concat]
    split
    · rfl
    · rw [Prime.span] at l
      exact ih _ (by omega)

theorem later (w : List Prime.Tile) (s : Tape) :
    drop (literal w s) (Prime.span w)=s := by
  induction w with
  | nil => funext i;simp [drop,literal,Prime.span]
  | cons a w ih => rw [literal,Prime.span,Rec.split,Rec.tail];exact ih

theorem rotate (w : List Prime.Tile) (s : Tape) :
    fillTrace shifted (Prime.tape w s)=literal w (fillTrace shifted s) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    have h : ∀t, walk shifted (rot t).testBit (Prime.rays t)=shifted := by decide +kernel
    have e := Repeat.packed shifted
      (Rec.concat (rot t).testBit (Prime.rays t) (fillTrace shifted (Prime.tape w s)))
    rw [Race.Guard.Stable.unpack (h t),rot,←Repeat.many_ok,Repeat.unpacked,Repeat.unpacked,
      ih,Repeat.many_ok] at e
    exact e

theorem aligned (h : Stable s) : drop (seed p s) 108=fillTrace shifted s := by
  have a := Repeat.unpacked (stack 5) s
  rw [stack,Field.cycle h] at a
  have t : reserve 5 s=s := a
  rw [seed,Machine.Fixed.supply,show 108=16+(8+84) from rfl,Rec.split,Rec.tail,
    Machine.Fixed.preload,Rec.split,bootLoad,Rec.tail,t,←Wake.rawField]
  change drop (send _ (send _ (Wake.field 0 (false::parse "00000") s))) (14+70)=_
  rw [Rec.split,Wake.shift,Wake.field,show 14=extent false from rfl,Wake.step,Wake.slide]
  have e := Wake.eat 1 (parse "00000") (send (Wake.phase 0) s)
  rw [show width (parse "00000")=70 from rfl] at e
  rw [e _ (by decide)]
  have r : fillTrace history s=s := Field.cycle h 1
  have z := Repeat.unpacked phase (fillTrace shifted s)
  rw [←fill_append,show phase++shifted=history by rfl,r] at z
  exact z

theorem programWord (a : Script) (p : Bits) (j : Nat) :
    drop (boot a p) (ray j)=fillTrace shifted (feed a j) := by
  induction j with
  | zero => exact aligned (stable _ _)
  | succ j ih =>
    rw [show ray (j+1)=ray j+87726 by unfold ray;omega,Rec.split,ih,peel a j,rotate,
      ←(a j).width,later]

theorem window (a : Script) (p : Bits) (j i : Nat) (h : i<87726) :
    boot a p (ray j+i)=literal (a j).tiles empty i := by
  change drop (boot a p) (ray j) i=_
  rw [programWord,peel a j,rotate]
  exact earlier _ _ _ _ (by rw [Op.width];exact h)

theorem periodic (a : Script) (p : Bits) (j m : Nat)
    (h : ∀u≥j, a (u+m)=a u) (r : Nat) (l : ray j≤r) :
    boot a p (r+87726*m)=boot a p r := by
  let i := (r-108)/87726
  let v := (r-108)%87726
  have hv : v<87726 := by unfold v;omega
  have hi : j≤i := by unfold i;unfold ray at l;omega
  have q : r=ray i+v := by unfold i v ray;unfold ray at l;omega
  rw [q,show ray i+v+87726*m=ray (i+m)+v by unfold ray;omega,window _ _ _ _ hv,
    window _ _ _ _ hv,h i hi]

end Field.Pair.Hybrid

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
