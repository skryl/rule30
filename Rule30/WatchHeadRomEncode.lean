import Rule30.WatchHeadRomGate

/-!
The periodic backgrounds are fixed across programs of every
length and all initial ranks. The right endpoint accounts for
the rotation of the period-450 tail.
-/
namespace Rule30.HeadRom

def background : Period where
  bits := List.ofFn fun i : Fin 450 => wall.testBit i.val
  positive := by rw [List.length_ofFn];decide

def stop (d : Deck) (s : Nat) : Int := lane d.length+420*↑(32*s+1:Nat)%450

def patch (d : Deck) (s : Nat) := List.ofFn fun i : Fin (stop d s-HeadPilot.origin s).toNat =>
  live d s (HeadPilot.origin s+↑i.val)

def install (d : Deck) (f : List Bool → Nat) : Encoding where
  left := Watched.code.right
  right := background
  start := fun w => HeadPilot.origin (f w)
  data := fun w => patch d (f w)

theorem blank (d : Deck) (s : Nat) (i : Int) (a : i<HeadPilot.origin s) : live d s i=false := by
  have h : Center.Edge (seed d) 0 := by
    refine ⟨by rfl,?_⟩
    intro j b
    rw [seed,if_pos b]
  rw [live,Ruler.frame]
  apply (h.after _).2
  unfold HeadPilot.origin at a
  omega

theorem high (d : Deck) (s n : Nat) : live d s (stop d s+↑n)=background.read n := by
  have a : background.read n=wall.testBit (n%450) := by
    simp only [Period.read,background,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  rw [live,rotate _ _ _ (by unfold stop;omega),a,pattern,
    show ((stop d s+↑n-lane d.length+30*↑(32*s+1:Nat))%450).toNat=n%450 by unfold stop;omega]

theorem encoded (d : Deck) (f : List Bool → Nat) (w : List Bool) :
    (install d f).row w=live d (f w) := by
  let s := f w
  funext i
  rw [Encoding.row]
  change (if i<HeadPilot.origin s then Watched.code.right.read (HeadPilot.origin s-i-1).toNat else
    let k := (i-HeadPilot.origin s).toNat
    if h : k<(patch d s).length then (patch d s).get ⟨k,h⟩
    else background.read (k-(patch d s).length))=live d s i
  split
  · rename_i a
    rw [blank _ _ _ a]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show HeadPilot.origin s+↑(i-HeadPilot.origin s).toNat=i by omega]
  rename_i a
  have p : HeadPilot.origin s<stop d s := by unfold HeadPilot.origin stop lane;omega
  simp only [patch,List.length_ofFn] at a ⊢
  rw [←high d s,
    show stop d s+↑((i-HeadPilot.origin s).toNat-(stop d s-HeadPilot.origin s).toNat:Nat)=i by omega]

end Rule30.HeadRom
