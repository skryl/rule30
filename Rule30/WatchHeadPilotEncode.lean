import Rule30.WatchHeadPilotClock

/-!
The upper exterior rotates by 110 cells every tick. Adjusting the
finite patch by fewer than 143 cells therefore fixes both exteriors
for all inputs, without restricting the initial residue.
-/
namespace Rule30.HeadPilot
open Ruler (frame)

def rightWord : Nat := 0x67ed771fce0944681cc7dbab09da122a6792

def background : Period where
  bits := List.ofFn fun i : Fin 143 => rightWord.testBit i.val
  positive := by rw [List.length_ofFn];decide

def origin (s : Nat) : Int := -2*↑(32*s+1:Nat)
def stop (s : Nat) : Int := 7+33*↑(32*s+1:Nat)%143

def patch (s : Nat) :=
  List.ofFn fun i : Fin (stop s-origin s).toNat => live s (origin s+↑i.val)

def install (f : List Bool → Nat) : Encoding where
  left := Watched.code.right
  right := background
  start := fun w => origin (f w)
  data := fun w => patch (f w)

theorem leftmost : Center.Edge seed 0 := by
  refine ⟨by decide,?_⟩
  intro j a
  rw [seed,if_pos (by omega)]

theorem blank (s : Nat) (i : Int) (a : i<origin s) : live s i=false := by
  rw [live,frame]
  apply (leftmost.after _).2
  unfold origin at a
  omega

theorem periodBit (n : Nat) : background.read n=rightWord.testBit (n%143) := by
  simp only [Period.read,background,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]

theorem shift (j : Int) :
    localRule (tail j) (tail (j+1)) (tail (j+2))=tail (j+110) := by
  have g : ∀ i : Fin 143, localRule (tail (7+↑i.val)) (tail (7+↑i.val+1))
      (tail (7+↑i.val+2))=tail (7+↑i.val+110) := by decide +kernel
  let d := ((j-7)%143).toNat
  have e := g ⟨d,by unfold d;omega⟩
  have p (a : Int) : tail (j+a)=tail (7+↑d+a) := by
    rw [tail,tail,show (j+a-7)%143=(7+↑d+a-7)%143 by unfold d;omega]
  have z := p 0
  rw [Int.add_zero,Int.add_zero] at z
  rw [z,p 1,p 2,p 110]
  exact e

theorem rotate (t : Nat) (i : Int) (h : 7≤i) :
    frame seed t i=tail (i+110*↑t) := by
  induction t generalizing i with
  | zero => simp [Ruler.origin,seed,show ¬i<0 by omega,show ¬i<7 by omega]
  | succ t ih =>
    rw [tick,ih _ h,ih _ (by omega),ih _ (by omega),
      show i+1+110*↑t=i+110*(t:Int)+1 by omega,show i+2+110*↑t=i+110*(t:Int)+2 by omega,
      shift,show i+110*↑t+110=i+110*↑(t+1:Nat) by omega]

theorem high (s n : Nat) : live s (stop s+↑n)=background.read n := by
  rw [live,rotate _ _ (by unfold stop;omega),periodBit,tail,
    show ((stop s+↑n+110*↑(32*s+1:Nat)-7)%143).toNat=n%143 by unfold stop;omega]
  rfl

theorem encoded (f : List Bool → Nat) (w : List Bool) :
    (install f).row w=live (f w) := by
  let s := f w
  funext i
  rw [Encoding.row]
  change (if i<origin s then Watched.code.right.read (origin s-i-1).toNat else
    let k := (i-origin s).toNat
    if h : k<(patch s).length then (patch s).get ⟨k,h⟩
    else background.read (k-(patch s).length))=live s i
  split
  · rename_i a
    rw [blank _ _ a]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show origin s+↑(i-origin s).toNat=i by omega]
  rename_i a
  have p : origin s<stop s := by unfold origin stop;omega
  simp only [patch,List.length_ofFn] at a ⊢
  rw [←high s,show stop s+↑((i-origin s).toNat-(stop s-origin s).toNat:Nat)=i by omega]

end Rule30.HeadPilot
