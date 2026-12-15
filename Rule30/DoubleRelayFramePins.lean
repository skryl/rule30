import Rule30.DoubleRelayBlocksOnline
import Rule30.DoubleRelayFixedSlot

/-!
Three simultaneous raw command bits at the beginning of a frame.
A fixed calibration of the first three upper pins removes the
triangular input mask before the active bit is supplied.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Frame
open Wire (At Tape site)

def offset (pre : Tape) : Int := -22*↑pre.length-18

def image (pre : Tape) (b : Bool) :=
  OutPort.tape (pre++[Fixed.digit b]) (Wire.target 0) (offset pre)

def mask (pre : Tape) := image pre false

variable {m : Nat} {x : Row} {q b : Bool} {pre ds : Tape}

theorem pin (h : At m x (pre++Fixed.digit b::ds) q) :
    x (site m (pre++Fixed.digit b::ds).length+offset pre)=image pre b := by
  have a := h.live.base (offset pre) (by unfold offset;omega)
  rw [Wire.view,Wire.localRow,Int.add_comm] at a
  rw [a,image,Fixed.tapeJoin,Fixed.tapeJoin]
  have z : Routing.Op.Pins (OutPort.tape ds (Wire.target m)) (0:Nat) (Wire.target 0) :=
    fun i l r => by omega
  have g := OutPort.tapePins pre (OutPort.loadPins (Fixed.digit b) z)
  exact g _ (by unfold offset;omega) (by unfold offset;omega)

theorem after (h : At m x (pre++Fixed.digit b::ds) q) :
    let s := site m (pre++Fixed.digit b::ds).length
    run x (13*pre.length) (s+offset pre+↑(13*pre.length))=b := by
  have a := (consume h).mark
  rw [Wire.high,show decide (2≤(Fixed.digit b).val)=b by cases b <;> rfl] at a
  dsimp only
  rw [← a]
  congr 1
  simp only [List.length_append,List.length_cons]
  unfold offset Wire.site Window.center
  omega

theorem change (pre : Tape) (b : Bool) : image pre b=(b ^^ mask pre) := by
  let n := pre.length+1
  let s := site n n
  let word (c : Bool) := pre++[Fixed.digit c]
  let row (c : Bool) := Wire.board n (word c) false
  have len (c : Bool) : (word c).length=n := by simp [word,n]
  have live (c : Bool) : At n (row c) (word c) false := Wire.loaded (len c)
  let j := s+offset pre+↑(13*pre.length)
  have up (c : Bool) : run (row c) (13*pre.length) j=c := by
    have e := after (pre:=pre) (ds:=[]) (b:=c) (live c)
    change run _ _ (site n (word c).length+_+_)=_ at e
    rw [len] at e
    exact e
  have raw (c : Bool) : row c (s+offset pre)=image pre c := by
    have e := pin (pre:=pre) (ds:=[]) (b:=c) (live c)
    change row c (site n (word c).length+_)=_ at e
    rw [len] at e
    exact e
  have common : ∀ i, j-↑(13*pre.length)<i → row b i=row false i := by
    intro i hi
    dsimp only [j,s,offset] at hi
    rw [show row b i=Wire.board n (pre++[Fixed.digit b]) false i from rfl,
      show row false i=Wire.board n (pre++[Fixed.digit false]) false i from rfl,Wire.board,Wire.board]
    split
    · rw [Fixed.tapeJoin,Fixed.tapeJoin]
      exact OutPort.tapePins pre (Fixed.common _ _ _ _ _ _) _ (by omega) (by omega)
    rfl
  have g := Routing.Op.edge (row b) (row false) (13*pre.length) j common
  rw [up,up,show j-↑(13*pre.length)=s+offset pre by unfold j;omega,raw,raw] at g
  unfold mask
  cases b <;> cases u : image pre false <;> simp [u] at g ⊢ <;> first | assumption | contradiction

end Rule30.Two.Feedback.Five.Watch.Fold.Frame
