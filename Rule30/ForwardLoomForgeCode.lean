import Rule30.ForwardLoomForgeSafe
import Rule30.ForwardLoomForgeMarker

/-! One strip per raw input letter and one empty block of travel
per letter. Only the length and the place of the letter determine
the clock template. The bit itself chooses one literal site. -/
namespace Rule30.ForwardLoom.Forge

def late (n i : Nat) := decide (n%2=1 ∧ i%2=1)
def load (n i : Nat) (b : Bool) :=
  if late n i then relay b else block (slot i) b
def offset (n i : Nat) : Int := if late n i then -64 else 0

def line (w : Word) : Line := fun j =>
  let i := (j-↑w.length).toNat
  if j<↑w.length then 0
  else if h : i<w.length then load w.length i w[i] else 0

def board (w : Word) := row (line w)
def blank := row (fun _ => 0)
def width (w : Word) := 544*w.length

def encode (p : Nat) (h : 0<p) : Encoding where
  left := ⟨List.ofFn (fun i : Fin p => blank (27-↑i.val)),by simpa using h⟩
  right := ⟨List.ofFn (fun i : Fin p => blank (28+↑i.val)),by simpa using h⟩
  start w := 28-↑(width w)
  data w := List.ofFn (fun i : Fin (width w) => board w (28-↑(width w)+↑i.val))

def code := encode 272 (by decide)

variable (w : Word) (i : Nat) (j : Int)

theorem loaded (e : i<w.length) :
    line w (↑w.length+↑i)=load w.length i w[i] := by
  rw [line]
  rw [if_neg (by omega)]
  simp only [show (↑w.length+↑i-↑w.length:Int).toNat=i by omega,dif_pos e]

theorem away (e : j<↑w.length ∨ j≥2*↑w.length) : line w j=0 := by
  rw [line]
  split
  · rfl
  rw [dif_neg (by omega)]

theorem repeat_blank (j k : Int) (e : j%272=k%272) : blank j=blank k := by
  unfold blank row now lane
  rw [show (j+244-↑(0:Nat))%272=(k+244-↑(0:Nat))%272 by omega]

theorem exterior (e : j<28-↑(width w) ∨ j≥28) : board w j=blank j := by
  unfold board blank row now lane
  unfold width at e
  rw [away _ _ (by omega)]

private theorem packed (p : Nat) (h : 0<p) (l : p=272) :
    (encode p h).row w=board w := by
  funext k
  rw [Encoding.row]
  dsimp only [encode]
  simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  unfold width
  subst p
  split
  · rw [exterior w k (by unfold width;omega)]
    exact repeat_blank _ _ (by omega)
  split
  · congr 1;omega
  rw [exterior w k (by unfold width;omega)]
  exact repeat_blank _ _ (by omega)

theorem encoded : code.row w=board w := packed _ _ _ rfl

end Rule30.ForwardLoom.Forge
