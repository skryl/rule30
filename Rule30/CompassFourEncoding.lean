import Rule30.CompassFourAlarm

/-!
A literal finite patch between two fixed periods. The input list
represents an ordinary binary integer in least-significant-bit order.
Preparation uses finite forward evaluation only.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall

def pair (x : Fin 4) (w : List Bool) := input x (Watched.pack w)
def size (p : Registers) : Nat := 54+512*rank p
def patch (p : Registers) := List.ofFn fun i : Fin (size p) => build p (cut p+1+i.val)

def code (x : Fin 4) : Encoding where
  left := Watched.code.left
  right := Watched.code.right
  start w := cut (pair x w)+1
  data w := patch (pair x w)

theorem left (i : Nat) : Watched.code.left.read i=Watched.wall 0 (-(i:Int)) := by
  have e : ∀ k : Fin 7, Watched.code.left.read k.val=Watched.wall 0 (-(k.val:Int)) :=
    by decide +kernel
  have r : Watched.code.left.read i=Watched.code.left.read (i%7) := by
    unfold Period.read
    congr 1
    exact Fin.ext (show i%7=(i%7)%7 by omega)
  rw [r,e ⟨i%7,by omega⟩,Watched.wall,Watched.wall]
  simp only
  rw [show (-(↑(i%7):Int)%7).toNat=(-(i:Int)%7).toNat by omega]

theorem encoded (x : Fin 4) (w : List Bool) :
    (code x).row w=build (pair x w) := by
  let p := pair x w
  funext j
  rw [Encoding.row]
  change (if j<cut p+1 then Watched.code.left.read (cut p+1-j-1).toNat else
    let k := (j-(cut p+1)).toNat
    if h : k<(patch p).length then (patch p).get ⟨k,h⟩
    else Watched.code.right.read (k-(patch p).length))=build p j
  split
  · rw [left,← (exterior p (cut p+1-j-1).toNat).1,
      show cut p-↑(cut p+1-j-1).toNat=j by omega]
  · dsimp only
    split
    · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
      rw [show cut p+1+↑(j-(cut p+1)).toNat=j by omega]
    · rename_i h
      simp only [patch,List.length_ofFn,size] at h
      have hi : 54≤j := by unfold cut at h;omega
      rw [← show 54+(↑(j-54).toNat:Int)=j by omega,(exterior p _).2]
      simp [Watched.code,Period.read]

theorem executes (x : Fin 4) (w : List Bool) (n : Nat) :
    Ruler.frame ((code x).row w) (512*n)=build (states (pair x w) n) := by
  rw [encoded,forever]

theorem test (w : List Bool) : reports ((code 1).row w) ↔ 0<Watched.pack w := by
  rw [encoded,pair,nonzero]

end Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall
