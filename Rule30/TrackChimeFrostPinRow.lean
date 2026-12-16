import Rule30.TrackChimeFrostGridResult

/-! The fixed header comes first. A blank separates it from
the data. Payload bit i occupies site K−i. The input is the
only variable binary field at fixed length. -/
namespace Rule30.TrackChime.Frost.Pin
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin)
set_option Elab.async false
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word)

def zeros (m : Nat) : Word := List.replicate m false

theorem length (m : Nat) : (zeros m).length=m := List.length_replicate

theorem width : origin p w=origin p []+w.length := by
  rw [size,size,(TrackOrigin.compact p w).2.2,(TrackOrigin.compact p []).2.2]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem widthZero : origin p (zeros w.length)=origin p w := by
  rw [width,length,width p w]

def bits (i : Int) :=
  if ↑(origin p [])<i ∧ i≤↑(origin p w) then
    w[(↑(origin p w)-i).toNat]?.getD false
  else literal p [] i

theorem pin (i : Nat) (l : i<w.length) :
    bits p w (↑(origin p w)-↑i)=w[i] := by
  have := width p w
  rw [bits,if_pos (by omega),show (↑(origin p w)-(↑(origin p w)-↑i:Int)).toNat=i by omega,
    List.getElem?_eq_getElem l]
  rfl

theorem outside (i : Int) (l : i≤↑(origin p []) ∨ ↑(origin p w)<i) :
    bits p w i=literal p [] i := if_neg (by omega)

def layout : Layout p w where
  bits := bits p w
  first := by
    have := size p []
    exact ⟨by rw [outside _ _ _ (.inl (by omega))];exact (literalEdge p []).1,fun i l =>
      by rw [outside _ _ _ (.inl (by omega))];exact (literalEdge p []).2 i l⟩
  last := by
    have := width p w
    intro i l
    rw [outside _ _ _ (.inr l)]
    exact Frost.blank _ _ _ (by omega)

def ready := @Grid.seed p w (layout p w)
def replay := @Grid.inRow p w (layout p w)

/-- Only the length and fixed table determine the template.
The raw input pins will be filled by the initial binary patch. -/
def template (m : Nat) := Grid.seed p (zeros m)

def start (i : Int) : Grid.Tile p :=
  {template p w.length i with bit := bits p w i}

theorem readyBit (i : Int) : (ready p w i).bit=bits p w i := rfl

theorem literalPin (i : Nat) (l : i<w.length) :
    (start p w (↑(origin p w)-↑i)).bit=w[i] := pin p w i l

theorem sameTemplate (v : Word) (e : v.length=w.length) (i : Int) :
    {start p w i with bit := false}={start p v i with bit := false} := by
  simp only [start,e]

end Rule30.TrackChime.Frost.Pin
