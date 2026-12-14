import Rule30.WatchHeadEmitterEvent

/-!
Installation on the same two backgrounds for both settings,
every input and all pairs of four-entry tables. One may choose
the literal as the first input bit or as a fixed program bit.
-/
namespace Rule30.HeadEmitter
open Rotor.Front.Pair.Compass.Pulse (Word)
open HeadRom (Deck launch stop background)
open CTS (Program)

structure Book where
  code : Bool → Fin 4 → Word
  mark : Fin 4
  mask : Fin 16

def catalog (p : Book) (u : Word) : Catalog where
  rules := fun b i => p.code b ⟨i%4,by omega⟩
  marker := p.mark.val
  mask := p.mask
  input := u

def machine (p : Book) (c : Bool) : Program where
  size := 4
  positive := by decide
  rules := fun i => p.code (c ^^ p.mask.val.testBit i.val) i

def origin (s : Nat) := edge (32*s+1)

def patch (c : Bool) (d : Deck) (s : Nat) :=
  List.ofFn fun i : Fin (stop d s-origin s).toNat => live c d s (origin s+↑i.val)

def encoding (p : Book) (f : Word → Bool) : Encoding where
  left := Watched.code.right
  right := background
  start := fun u => origin (launch 0 u)
  data := fun u => patch (f u) (deck (catalog p u)) (launch 0 u)

def frontBit (w : Word) := w.head?.getD false

theorem blank (c : Bool) (d : Deck) (s : Nat) (i : Int) (a : i<origin s) :
    live c d s i=false :=
  (edgeAt c d (32*s+1)).2 i a

theorem high (c : Bool) (d : Deck) (s n : Nat) :
    live c d s (stop d s+↑n)=background.read n := by
  rw [live,upper _ _ _ _ (by unfold HeadRom.stop HeadRom.lane;omega)]
  exact HeadRom.high d s n

theorem input (p : Book) (f : Word → Bool) (u : Word) :
    (encoding p f).row u=state (f u) (catalog p u) 0 u := by
  let s := launch 0 u
  let d := deck (catalog p u)
  let c := f u
  funext i
  rw [Encoding.row,state,row]
  dsimp only [encoding]
  change (if i<origin s then Watched.code.right.read (origin s-i-1).toNat else
    let k := (i-origin s).toNat
    if h : k<(patch c d s).length then (patch c d s).get ⟨k,h⟩
    else background.read (k-(patch c d s).length))=live c d s i
  split
  · rename_i a
    rw [blank _ _ _ _ a]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show origin s+↑(i-origin s).toNat=i by omega]
  rename_i a
  have z : origin s<stop d s := by unfold origin edge HeadRom.stop HeadRom.lane;omega
  simp only [patch,List.length_ofFn] at a ⊢
  rw [←high c d s,
    show stop d s+↑((i-origin s).toNat-(stop d s-origin s).toNat:Nat)=i by omega]

theorem physical (p : Book) (u : Word) (j : Int) (a : j≤ -8) (bound : Nat) :
    ∃ t,bound<t ∧ Ruler.frame ((encoding p (fun _ => false)).row u) t j≠
      Ruler.frame ((encoding p (fun _ => true)).row u) t j := by
  rw [input,input]
  exact active (deck (catalog p u)) (launch 0 u) j a bound

end Rule30.HeadEmitter
