import Rule30.TrackChimeSlateLoader

/-! A finite literal patch on blank exteriors. The first one
is at 15. The default layout ends just before the number of
initial binary dividers. The final column itself is also free. -/
namespace Rule30.TrackChime.Frost
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Divider (origin)
set_option Elab.async false
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word)

/-- The scan works uniformly for all finite patches in this range.
The original literal layout remains the default. -/
class Layout where
  bits : Row
  first : Center.Edge bits 15
  last : ∀i : Int,↑(origin p w)<i → bits i=false

def literal : Row := fun i => (TrackOrigin.literal p).row w (i-15)

theorem size : origin p w=15+((TrackOrigin.literal p).data w).length := by
  unfold origin Sieve.base Sieve.rim
  omega

theorem literalEdge : Center.Edge (literal p w) 15 := by
  unfold literal
  rw [TrackOrigin.literalRow]
  exact ⟨(TrackOrigin.ready p w).1.1,fun i h => (TrackOrigin.ready p w).1.2 _ (by omega)⟩

theorem blank (i : Int) (l : ↑(origin p w)≤i) : literal p w i=false := by
  rw [literal,TrackOrigin.literalRow]
  apply TrackOrigin.tail
  rw [size] at l
  simp only [TrackOrigin.literal,List.length_append,List.length_cons,List.length_nil] at l
  omega

instance (priority := low) standard : Layout p w where
  bits := literal p w
  first := literalEdge p w
  last := fun i l => blank p w i (Int.le_of_lt l)

variable [layout : Layout p w]

def row : Row := layout.bits

theorem edge : Center.Edge (row p w) 15 := layout.first

theorem beyond (i : Int) (h : ↑(origin p w)<i) : row p w i=false := layout.last _ h

theorem above (i : Int) (l : ↑(origin p w)≤i) :
    Ruler.frame (row p w) 1 i=row p w i := by
  rw [Ruler.frame,run,run,Rule30.step,show i+↑(1:Nat)-1=i by omega,
    beyond p w (i+↑(1:Nat)) (by omega),beyond p w (i+↑(1:Nat)+1) (by omega)]
  simp [localRule]

def limit (k : Nat) := origin p w+2*2^k-15

theorem below (k : Nat) :
    Ruler.frame (row p w) (1*2^k) (↑(origin p w)-↑(limit p w k))≠
      row p w (↑(origin p w)-↑(limit p w k)) := by
  have := size p w
  have b := Nat.two_pow_pos k
  have v : ↑(origin p w)-↑(limit p w k)=15-(↑(2^k:Nat):Int)-↑(2^k:Nat) := by
    unfold limit;omega
  rw [v,Nat.one_mul,Ruler.frame,Int.sub_add_cancel,((edge p w).after _).1,
    (edge p w).2 _ (by omega)]
  decide

def board : Clock where
  x := row p w
  d := ↑(origin p w)
  P := 1
  E := 0
  B := limit p w
  H := above p w
  L := below p w

theorem unit : (board p w).P=1 := rfl

theorem range (k : Nat) :
    k≤(board p w).distance k ∧ (board p w).distance k≤limit p w k := by
  refine ⟨?_,(Odometer.first_spec _ _).1⟩
  induction k with
  | zero => omega
  | succ k ih => exact Nat.lt_of_le_of_lt ih (Sieve.strict (board p w) (Nat.lt_succ_self k))

def sample (x : Row) (n j : Nat) := run x (n+j/2) (↑n-↑(j/2:Nat)-↑(j%2:Nat))

/-- With launch n, scan the two adjacent bits westwards on
each ordinary tick. At a rightmost difference the raw bit is high. -/
theorem direct (n j : Nat) (b : Bool)
    (g : Pulse.Signal (row p w) n (-↑j) b) : sample (row p w) n j=b := by
  have f := Pulse.edge g (j/2)
  have v := ((edge p w).after (j/2)).2 (-↑j+↑(j/2:Nat)) (by omega)
  rw [v,Bool.false_xor] at f
  rw [sample,show ↑n-↑(j/2:Nat)-↑(j%2:Nat)=Pulse.column n (-↑j) (j/2) by unfold Pulse.column;omega]
  exact f

end Rule30.TrackChime.Frost
