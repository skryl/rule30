import Rule30.TrackBeaconShuffle

/-! All variable slots have a common width, including the blanks.
The placement of both banks is recoverable from raw CTS length. -/
namespace Rule30.TrackBeacon.Shuffle
open DoubleRelay.Bobbin Script.Deck
open Residue.Deck
set_option Elab.async false

def piece (a : Slot) := cell (.plain .seek (letter a))
def field (u : Slots) := u.flatMap piece
def width := X.length

theorem wide : 0<width := Residue.Deck.length

theorem widthOf (a : Slot) : (piece a).length=width := by
  rw [width,X,piece,cell,cell,wrap,wrap,Weave.length,Weave.length,Track.Alphabet.block_length,
    Track.Alphabet.block_length]
  have g (b : Nat) : Track.width Script.machine b (.cell false (.plain .seek (letter a)))=
      Track.width Script.machine b (.cell false (token .X)) := by
    cases a with
    | none => rfl
    | some v => cases v <;> rfl
  rw [g]

theorem measure (K : Nat) (h : ∀a,(piece a).length=K) (u : Slots) : (field u).length=u.length*K := by
  induction u with
  | nil => simp [field]
  | cons a u ih =>
    rw [field,List.flatMap_cons,List.length_append,←field,h,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem size (u : Slots) : (field u).length=u.length*width := measure width widthOf u

variable {m : Nat} (p : Script.Table m) (i : Fin m)

theorem format (u : Slots) :
    raw p i u=lead++field u++middle p i++field u++tail p i := by
  have eq : raw p i u=
      (Track.mark true (cells p i u)++[Track.Sym.last]).flatMap wrap := by
    rw [raw,command,Track.Alphabet.input,Track.Alphabet.raw,Track.Alphabet.tape,
      Weave.input,List.flatMap_assoc]
    rfl
  rw [eq]
  simp only [cells,load,contents,registers,List.cons_append,Track.mark,List.map_append,
    List.map_cons,List.map_nil,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.nil_append,List.append_assoc,middle,tail,field,side,
    List.flatMap_map]
  rfl

theorem normal (x y : Nat) : raw p i (sorted x y)=Script.input p ⟨i,x,y⟩ := by
  rw [format,shape,field,sorted,List.flatMap_append,List.flatMap_replicate,List.flatMap_replicate]
  rfl

def fixedLength := lead.length+(middle p i).length+(tail p i).length
def number (n : Nat) := (n-fixedLength p i)/(2*width)

theorem length (u : Slots) :
    (raw p i u).length=fixedLength p i+u.length*(2*width) := by
  rw [format]
  simp only [fixedLength,List.length_append,size]
  have a (k n x y z : Nat) :
      x+n*k+y+n*k+z=x+y+z+n*(2*k) := by rw [Nat.two_mul,Nat.mul_add];ac_rfl
  exact a _ _ _ _ _

theorem slotsOf (u : Slots) : number p i (raw p i u).length=u.length := by
  have f (k n v : Nat) (h : 0<k) : (v+n*(2*k)-v)/(2*k)=n := by
    rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel _ (Nat.mul_pos (by decide) h)]
  rw [number,length]
  exact f _ _ _ wide

end Rule30.TrackBeacon.Shuffle
