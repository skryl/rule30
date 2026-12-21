import Rule30.BobbinLogicTailPrimeEpochCascadeRun

/-!
A direct physical installation at the start of an Epoch beat.
The phase-eleven eastern half-line is common to all initial rows.
In order of increasing ray number, the finite prefix consists of
the fixed 14 cells, A and B, the 27 program cells, then Y and Z.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Cascade
open Program.Stream
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Grid.Revisit.Visit
open Ruler (frame)

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

def board (s : Tape) := frame (Memory.source s) 7
def row (i : Nat) (a b : Bool) (s : Tape) := board (install programs i a b s)
def data (x : Row) (j : Nat) := stateAt x (24*j)

theorem east (s : Tape) : Three.East (board s) 11 :=
  Three.East.stays (Quad.Pulse.Beat.Toggle.installed (Half.load s)).1 7

theorem fixed (s : Tape) (j : Nat) (l : j<14) : board s (-↑j)=(15981:Nat).testBit j := by
  have f : Same 14 (Half.load s) (6248:Nat).testBit := by
    intro i h
    rw [Half.load,Crystal.plate,Rec.concat,if_pos h]
  have z : ∀j : Fin 14,
      fillTrace (Quad.Pulse.Beat.Toggle.strip 7) (6248:Nat).testBit j.val =
        (15981:Nat).testBit j.val := by decide +kernel
  change Three.western (board s) j=_
  rw [board,Memory.source,Quad.Pulse.Beat.Toggle.action (Quad.Pulse.Beat.Toggle.installed _).1,
    (Quad.Pulse.Beat.Toggle.installed _).2,fillLocalMany f _ j l]
  exact z ⟨j,l⟩

theorem launched (s : Tape) (j : Nat) : data (board s) j=age j s := by
  rw [data,stateAt,board,←Ruler.add]
  exact aligned s j

theorem atZero (s : Tape) (j : Nat) : board s (-↑(14+j:Nat))=s j := by
  have h := congrFun (launched s 0) j
  rw [data,stateAt,Nat.mul_zero,Ruler.origin] at h
  exact h

theorem layout (i : Nat) (a b : Bool) (s : Tape) :
    let x := row i a b s
    Three.East x 11 ∧
    (∀j : Nat, j<14 → x (-↑j)=(15981:Nat).testBit j) ∧
    x (-14)=a ∧ x (-15)=b ∧
    (∀j<27, x (-↑(16+j:Nat))=take 31 i programs (2+j)) ∧
    (∀j, x (-↑(43+j:Nat))=s j) := by
  refine ⟨east _,fixed _,?_,?_,?_,?_⟩
  · exact atZero _ 0
  · exact atZero _ 1
  · intro j l
    rw [row,show 16+j=14+(2+j) by omega,atZero,install,
      if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  intro j
  rw [row,show 43+j=14+(29+j) by omega,atZero,install,
    if_neg (by omega),if_neg (by omega),if_neg (by omega),show 29+j-29=j by omega]

theorem site (x : Row) (j d : Nat) :
    data x j d=Rule30.run x (24*j) (↑(24*j:Nat)-↑(14+d:Nat)) :=
  Memory.raw _ _ _

theorem physical (i : Fin 4096) (a b : Bool) (s : Tape) :
    let x := row i.val a b s
    PairLaw i.val (data x 0) (data x 1) (data x 2) := by
  dsimp only [row]
  rw [launched,launched,launched]
  exact cascade i a b s

end Field.Pair.Prime.Epoch.Half.Memory.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
