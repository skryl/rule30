import Rule30.BobbinLogicTailPrimeEpochTurn

/-!
A program word at the western end of the period-20 source. One
24-tick certificate specifies the entire next program word. A second
calculation on an arbitrary finite operand describes as many low bits
as are needed, without fixing anything to their west.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Program
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Grid.Revisit.Visit

open Ruler (frame)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

variable {s : Tape} {n m i j z y w : Nat}

def tape (n z : Nat) (s : Tape) := Rec.concat z.testBit n s
def source (n z : Nat) (s : Tape) := Quad.Pulse.Beat.Toggle.board (tape n z s)
def advance (n z : Nat) (s : Tape) := drop (fillTrace (stack 2) (tape n z s)) n
def output (n z w : Nat) := Repeat.manyBits (stack 2) (z ||| (w <<< n)) >>> n
def register (n : Nat) (x : Row) (t : Nat) := drop (Three.western (frame x t)) n

theorem east (n z : Nat) (s : Tape) : Three.East (source n z s) 4 := (Quad.Pulse.Beat.Toggle.installed _).1

theorem west (n z : Nat) (s : Tape) (i : Nat) :
    source n z s (-↑(n+i:Nat))=s i := by
  change Three.western (Quad.Pulse.Beat.Toggle.board (tape n z s)) (n+i)=_
  rw [(Quad.Pulse.Beat.Toggle.installed _).2]
  exact congrFun (Rec.tail _ _ _) i

theorem cell (n : Nat) (x : Row) (t j : Nat) :
    register n x t j=Rule30.run x t (↑t-↑(n+j:Nat)) := by
  rw [register,drop,Three.western,Ruler.frame]
  congr 1
  omega

theorem low (n z : Nat) (s : Tape) : Same n (tape n z s) z.testBit :=
  fun _ l => if_pos l

theorem run (h : Repeat.manyBits (stack 2) z % 2^n=y) (s : Tape) :
    fillTrace (stack 2) (tape n z s)=tape n y (advance n z s) := by
  funext j
  by_cases l : j<n
  · rw [fillLocalMany (low n z s) _ j l,Repeat.many_ok,tape,Rec.concat,if_pos l,
      ←h,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  change _=Rec.concat y.testBit n (advance n z s) j
  rw [Rec.concat,if_neg l,advance,drop,Nat.add_sub_of_le (by omega : n≤j)]

theorem beat (h : Repeat.manyBits (stack 2) z % 2^n=y) (s : Tape) :
    frame (source n z s) 24=source n y (advance n z s) := by
  obtain ⟨e,d⟩ := Quad.Pulse.Beat.Toggle.installed (tape n z s)
  have q := Quad.Pulse.Beat.Toggle.clock e 2
  rw [d,run h] at q
  funext i
  by_cases l : 0<i
  · exact (Quad.Pulse.Beat.Toggle.periodic e 2 i l).trans ((east _ _ _ i l).symm)
  have r := congrFun (q.trans (Quad.Pulse.Beat.Toggle.installed (tape n y (advance n z s))).2.symm) (-i).toNat
  rwa [Three.western,Three.western,show -↑(-i).toNat=i by omega] at r

theorem packed (l : z<2^n) (h : Same m s w.testBit) :
    Same (n+m) (tape n z s) (z ||| (w <<< n)).testBit := by
  intro j hj
  rw [tape,Rec.concat,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases e : j<n
  · simp [e,show ¬n≤j by omega]
  have f := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt e)))
  rw [if_neg e,h _ (by omega),f]
  simp [Nat.le_of_not_lt e]

theorem action (l : z<2^n) (h : Same m s w.testBit) :
    Same m (advance n z s) (output n z w).testBit := by
  intro j hj
  rw [advance,drop,fillLocalMany (packed l h) (stack 2) (n+j) (by omega),
    Repeat.many_ok,output,Nat.testBit_shiftRight]

theorem read (n z : Nat) (s : Tape) : register n (source n z s) 0=s := by
  rw [register,Ruler.origin,source,(Quad.Pulse.Beat.Toggle.installed _).2,tape,Rec.tail]

end Field.Pair.Prime.Epoch.Half.Memory.Program
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
