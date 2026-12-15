import Rule30.ForwardLoomReelRecord

/-! A direct finite encoding between fixed periodic exteriors.
Each input position occupies one raw cell, with an extra
live flag. A single end record follows. -/
namespace Rule30.ForwardLoom.Reel
open HiddenTile

abbrev Word := List Bool

def item (w : Word) (n : Nat) : Record :=
  if h : n<w.length then .data w[n] else if n=w.length then .last else .empty

def tape (w : Word) : Stream := fun i => if i<0 then .empty else item w i.toNat

def plain (s : Stream) := tracks s (fun _ => false)
def install (w : Word) := row (plain (tape w))
def background := row (plain (fun _ => .empty))

def width (w : Word) := period*(w.length+1)
def encode (p : Nat) (h : p>0) : Encoding where
  left := ⟨List.ofFn (fun i : Fin p => background (-↑i.val)),by simpa using h⟩
  right := ⟨List.ofFn (fun i : Fin p => background (1+↑i.val)),by simpa using h⟩
  start w := 1-↑(width w)
  data w := List.ofFn (fun i : Fin (width w) => install w (1-↑(width w)+↑i.val))

def code := encode 442 (by decide)

variable (w : Word) (i j : Int)

theorem plainHas (s : Stream) : Has (plain s) s := installed _ _

theorem listItem (n : Nat) : tape w n=item w n := by
  rw [tape,if_neg (by omega),show (↑n:Int).toNat=n by omega]

theorem blank (e : i<0 ∨ ↑w.length<i) : tape w i=.empty := by
  rw [tape];split
  · rfl
  rw [item,dif_neg (by omega),if_neg (by omega)]

theorem background_period (e : i%442=j%442) : background i=background j := by
  unfold background row now braid lane plain tracks
  rw [show (i+25-↑(0:Nat))%26=(j+25-↑(0:Nat))%26 by omega,
    show (i+25-↑(0:Nat))/26%17=(j+25-↑(0:Nat))/26%17 by omega]

theorem outside (e : i≤ -↑(width w) ∨ 0<i) : install w i=background i := by
  unfold install background
  apply Classical.byContradiction
  intro bad
  obtain ⟨h,l⟩ := (fixed _ _ _).mp bad
  apply l
  unfold width period at e
  unfold plain tracks
  split
  · rfl
  split
  · rfl
  split
  · rw [blank _ _ (by omega)]
  split
  · rw [blank _ _ (by omega)]
  rfl

private theorem exact_code (p : Nat) (h : p>0) (l : p=442) : (encode p h).row w=install w := by
  funext j
  rw [Encoding.row]
  dsimp only [encode]
  simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  unfold width period
  subst p
  split
  · rw [outside w j (by unfold width period;omega)]
    exact background_period _ _ (by omega)
  split
  · congr 1;omega
  rw [outside w j (by unfold width period;omega)]
  exact background_period _ _ (by omega)

theorem encoded : code.row w=install w := exact_code _ _ _ rfl

end Rule30.ForwardLoom.Reel
