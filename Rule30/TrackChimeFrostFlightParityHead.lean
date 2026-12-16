import Rule30.TrackChimeFrostFlightParitySamples

/-! Track two finite controls at a station. The polarity flips
on each move. The hot flag is set permanently on the first actual
nonempty append. A speculative walk leaves it unchanged. -/
namespace Rule30.TrackChime.Frost.Flight.Parity
open HiddenTile.Ivy.Fifo (Word)
open Online (At gapAt period)
set_option Elab.async false
set_option maxHeartbeats 500000

def decode (odd hot a b c : Bool) : Option Bool :=
  if b=odd then some (if hot then a==odd else c != odd) else none

def head (f : Stream) (hot : Bool) (i n : Nat) :=
  decode (parity i) hot (f n) (f (n+unitAt i)) (f (n+unitAt i+unitAt i))

def mode (w : Word) (i n : Nat) (hot : Bool) :=
  if hot then age w≤n else n≤unitAt i

def direct (i n : Nat) (b : Bool) :=
  if b then n+4*unitAt i else n+2*unitAt i

variable {w u : Word} {n i : Nat} {b hot : Bool} {f : Stream}

theorem correctHead (h : Feed w f) (g : Online.At w i u n) (l : mode w i n hot) :
    head f hot i n=u.head? := by
  rw [head,decode]
  cases u with
  | nil => rw [empty h g];simp
  | cons d u =>
    rw [live h g,if_pos rfl,List.head?_cons]
    cases hot
    · rw [if_neg (by decide : false≠true),early h g l]
      cases d <;> cases parity i <;> decide
    rw [if_pos rfl,late h g l]
    cases d <;> cases parity i <;> decide

theorem forward (i n : Nat) (b : Bool) :
    direct i n b=n+Online.gapAt i [b] := by
  rw [direct,Online.gapAt,Nat.pow_add,unitAt]
  cases b <;> simp [Snap.depth] <;> omega

theorem walkTime (g : Online.At w i (b::u) n) :
    Online.At w (i+1) u (direct i n b) := by
  obtain ⟨_,_,_,_,e⟩ := stamp w n
  rw [forward]
  exact (Online.bare g ((e _).2.mpr rfl)).2

theorem keep (l : mode w i n hot) (b : Bool) :
    mode w (i+1) (direct i n b) hot := by
  cases hot <;> simp [mode,direct,stretched] at * <;> split <;> omega

theorem periodSize (g : Online.At w i u n) :
    age w+n≤Online.period i u := by
  rw [g,Snap.beginTime,Online.period,Drum.tail]
  exact Nat.mul_le_mul_right _ (show 1+Snap.pack u≤8^u.length by
    have := Snap.within u;omega)

theorem written (g : Online.At w i (b::u) n) {k : Nat} (p : 0<k) :
    mode w (i+1) (direct i n b+k*Online.period i (b::u)) true := by
  have t := Nat.le_mul_of_pos_left (Online.period i (b::u)) p
  have e := periodSize g
  simp only [mode,if_true]
  omega

end Rule30.TrackChime.Frost.Flight.Parity
