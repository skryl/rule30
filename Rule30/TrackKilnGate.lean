import Rule30.TrackKilnPass

/-!
A gate between two generated slots. The data at these slots are
independent. Their optional X(1) cells are 680 sites apart. After
the fourth generation, each of the four choices of those two cells
gives the two possible highs of the next retained record. No padding
claim is made about the six following sites.
-/
namespace Rule30.TrackKiln.Unit.Pair
open HiddenTile.Ivy.Fifo (Word)
open Plan Planes Packet
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8000

def pair (z t : Nat) := Packed.join 1 170 z t

def strip (a b c d : Bool) :=
  pair (seed true true a)
    (pair (seed false true false)
    (pair (seed true false false)
    (pair (seed false false false)
    (pair (seed true true b)
    (pair (seed false true c) (seed true false d))))))

def test (z : Nat) (f g : Bool) := toggle (toggle z 9 1 f) 689 1 g
def answer (u v : Bool) := [u,!u && v]

/-- The two vital writes and the response to every independent pair
of interventions. The final two source letters c,d remain arbitrary. -/
theorem gates (a b c d f g : Bool) :
    let z := evolve (strip a b c d) 77
    z.testBit 9=a ∧ z.testBit 689=b ∧
      slab (evolve (test z f g) 515) 0 2=answer (a ^^ f) (b ^^ g) := by
  decide +revert +kernel

variable {w : Word} {i : Nat} {a b c d : Bool}

/-- A seven-slot factor of an otherwise arbitrary source tape. -/
structure Band (w : Word) (i : Nat) (a b c d : Bool) : Prop where
  phase : i%4=2
  h0 : w[i]?=some a
  h1 : w[i+1]?=some false
  h2 : w[i+2]?=some false
  h3 : w[i+3]?=some false
  h4 : w[i+4]?=some b
  h5 : w[i+5]?=some c
  h6 : w[i+6]?=some d

private theorem join {x : Row} {i n s t : Nat}
    (h : Has x (base i) 170 s) (r : Has x (base (i+1)) n t) :
    Has x (base i) (170+n) (pair s t) := by
  rw [show base (i+1)=base i+↑(170:Nat) by unfold base;omega] at r
  exact h.append r

theorem Band.loaded (h : Band w i a b c d) : Has (board w) (base i) 1190 (strip a b c d) := by
  have p := h.phase
  have h0 : Has (board w) (base i) 170 (seed true true a) := by
    have q := placed h.h0
    rwa [Loaded,show allow i=true by unfold allow;apply decide_eq_true;omega,
      show keep i=true by unfold keep;apply decide_eq_true;omega] at q
  have h1 : Has (board w) (base (i+1)) 170 (seed false true false) := by
    have q := placed h.h1
    rwa [Loaded,show allow (i+1)=false by unfold allow;apply decide_eq_false;omega,
      show keep (i+1)=true by unfold keep;apply decide_eq_true;omega] at q
  have h2 : Has (board w) (base (i+2)) 170 (seed true false false) := by
    have q := placed h.h2
    rwa [Loaded,show allow (i+2)=true by unfold allow;apply decide_eq_true;omega,
      show keep (i+2)=false by unfold keep;apply decide_eq_false;omega] at q
  have h3 : Has (board w) (base (i+3)) 170 (seed false false false) := by
    have q := placed h.h3
    rwa [Loaded,show allow (i+3)=false by unfold allow;apply decide_eq_false;omega,
      show keep (i+3)=false by unfold keep;apply decide_eq_false;omega] at q
  have h4 : Has (board w) (base (i+4)) 170 (seed true true b) := by
    have q := placed h.h4
    rwa [Loaded,show allow (i+4)=true by unfold allow;apply decide_eq_true;omega,
      show keep (i+4)=true by unfold keep;apply decide_eq_true;omega] at q
  have h5 : Has (board w) (base (i+5)) 170 (seed false true c) := by
    have q := placed h.h5
    rwa [Loaded,show allow (i+5)=false by unfold allow;apply decide_eq_false;omega,
      show keep (i+5)=true by unfold keep;apply decide_eq_true;omega] at q
  have h6 : Has (board w) (base (i+6)) 170 (seed true false d) := by
    have q := placed h.h6
    rwa [Loaded,show allow (i+6)=true by unfold allow;apply decide_eq_true;omega,
      show keep (i+6)=false by unfold keep;apply decide_eq_false;omega] at q
  exact join h0 (join h1 (join h2 (join h3 (join h4 (join h5 h6)))))

end Rule30.TrackKiln.Unit.Pair
