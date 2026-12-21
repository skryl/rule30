import Rule30.BobbinLogicTailPrimeEpochInfinite
import Rule30.BobbinRelayRailTwinStageRaceGuardStable

/-!
A 17-ray plate driven by the fixed Q background. On each 24-tick
beat the instruction bit at ray 14 flips, all other plate cells
return, and the selected instruction acts on the entire western
register. The return statement is equality of complete rows.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Turn
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (alt)
open Ruler (frame)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

variable {x y s : Tape} {n i j : Nat} {b c : Bool}

def plate (b : Bool) : Nat := if b then 23516 else 7132
def instruction (b : Bool) : Trace :=
  digits (if b then "020212002122212002120200" else "002020122012121212121202")
def act (b : Bool) (s : Tape) := fillTrace (instruction b).reverse s
def stock (b : Bool) (s : Tape) := Rec.concat (plate b).testBit 17 s
def board (b : Bool) (s : Tape) := Quad.Pulse.Beat.Toggle.board (stock b s)
def register (x : Row) (t : Nat) := drop (Three.western (frame x t)) 17

theorem cell (x : Row) (t j : Nat) :
    register x t j=Rule30.run x t (↑t-↑(17+j:Nat)) := by
  rw [register,drop,Three.western,Ruler.frame]
  congr 1
  omega

theorem gate (x : Row) (t : Nat) :
    register x (t+1) 4=(register x t 4 ^^ (register x t 3 || register x t 2)) := by
  change frame x (t+1) (-21)=_
  rw [Three.drift]
  rfl

theorem input (b : Bool) (s : Tape) :
    Three.East (board b s) 4 ∧ Three.western (board b s)=stock b s :=
  Quad.Pulse.Beat.Toggle.installed _

theorem origin (b : Bool) (s : Tape) : register (board b s) 0=s := by
  rw [register,Ruler.origin,(input b s).2,stock,Rec.tail]

theorem west (b : Bool) (s : Tape) (i : Nat) :
    board b s (-↑(17+i:Nat))=s i := by
  change Three.western (board b s) (17+i)=_
  rw [(input b s).2]
  exact congrFun (Rec.tail _ _ _) i

theorem phaseBit (b : Bool) (s : Tape) : board b s (-14)=b := by
  change Three.western (board b s) 14=b
  rw [(input b s).2]
  cases b <;> rfl

theorem select (s : Tape) (z : Int) (l : z≠ -14) :
    board false s z=board true s z := by
  have h : ∀j : Fin 17, j.val≠14 →
      (plate false).testBit j.val=(plate true).testBit j.val := by decide +kernel
  unfold board Quad.Pulse.Beat.Toggle.board stock Rec.concat
  split
  · rfl
  split
  · exact h ⟨(-z).toNat,by assumption⟩ (by dsimp;omega)
  rfl

/-- Compute the full continuation after a prefix has received a trace. -/
theorem transfer (a : Trace) (s : Tape) (n : Nat) :
    drop (fillTrace a s) n=
      fillTrace (walk a (fillTrace a s) n) (drop s n) := by
  have v := Race.Guard.Stable.after a (fillTrace a s) n
  rw [Repeat.unpacked] at v
  rw [v,Repeat.packed]

theorem low (b : Bool) (s : Tape) (a : Trace) :
    Same 17 (fillTrace a (stock b s)) (Repeat.manyBits a (plate b)).testBit := by
  have h : Same 17 (stock b s) (plate b).testBit := fun _ l => if_pos l
  intro j l
  rw [fillLocalMany h _ _ l,Repeat.many_ok]

theorem path (b : Bool) (s : Tape) (a : Trace) :
    drop (fillTrace a (stock b s)) 17 =
      fillTrace (walk a (Repeat.manyBits a (plate b)).testBit 17) s := by
  rw [transfer,Profile.cover (low b s a),stock,Rec.tail]

theorem certificate (b : Bool) :
    Repeat.manyBits (stack 2) (plate b) % 2^17=plate (!b) ∧
    walk (stack 2) (Repeat.manyBits (stack 2) (plate b)).testBit 17=
      (instruction b).reverse := by
  cases b <;> decide +kernel

theorem full (b : Bool) (s : Tape) :
    fillTrace (stack 2) (stock b s)=stock (!b) (act b s) := by
  obtain ⟨m,h⟩ := certificate b
  funext j
  by_cases l : j<17
  · rw [low b s _ _ l,stock,Rec.concat,if_pos l,←m,Nat.testBit_mod_two_pow,
      decide_eq_true l,Bool.true_and]
  have u := path b s (stack 2)
  rw [h] at u
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  change drop (fillTrace (stack 2) (stock b s)) 17 k=drop (stock (!b) (act b s)) 17 k
  rw [u,stock,Rec.tail]
  rfl

theorem beat (b : Bool) (s : Tape) :
    frame (board b s) 24=board (!b) (act b s) := by
  obtain ⟨e,d⟩ := input b s
  have w := Quad.Pulse.Beat.Toggle.clock e 2
  rw [d,full] at w
  funext z
  by_cases l : 0<z
  · exact Quad.Pulse.Beat.Toggle.periodic e 2 z l
      |>.trans (((input _ _).1 z l).symm)
  have r := congrFun (w.trans (input (!b) (act b s)).2.symm) (-z).toNat
  rwa [Three.western,Three.western,show -↑(-z).toNat=z by omega] at r

def data (b : Bool) (s : Tape) : Nat → Tape
  | 0 => s
  | j+1 => act (alt b j) (data b s j)

theorem forever (b : Bool) (s : Tape) (j : Nat) :
    frame (board b s) (24*j)=board (alt b j) (data b s j) := by
  induction j with
  | zero => rw [Nat.mul_zero,Ruler.origin,Quad.Pulse.Beat.Toggle.alt_zero];rfl
  | succ j ih =>
    rw [Nat.mul_succ,Ruler.add,ih,beat,Quad.Pulse.Beat.Toggle.alt_next,data]

theorem atBeat (b : Bool) (s : Tape) (j : Nat) :
    register (board b s) (24*j)=data b s j := by
  rw [register,forever,(input _ _).2,stock,Rec.tail]

theorem command (b : Bool) (s : Tape) (j : Nat) :
    Rule30.run (board b s) (24*j) (↑(24*j:Nat)-14)=alt b j := by
  rw [show (↑(24*j:Nat)-14:Int)= -14+↑(24*j:Nat) by omega]
  change frame _ (24*j) (-14)=_
  rw [forever,phaseBit]

end Field.Pair.Prime.Epoch.Half.Memory.Turn
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
