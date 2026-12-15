import Rule30.HiddenTileOakFinal

/-! A literal linear size encoder. Its two exterior words are
fixed once, for all lengths, cards, data and selectors. -/
namespace Rule30.HiddenTile.Oak
open Rotor.Front.Pair.Compass (bit)
open Ash (period)
set_option maxRecDepth 4000

def left : Period := ⟨List.ofFn (fun j : Fin 101 => bit (-1-↑j.val)),by rw [List.length_ofFn];decide⟩
def phase (n : Nat) : Int := 100-10*↑(anchor n)
def quota (n : Nat) := 8800+7*anchor n
def width (n : Nat) := quota n+((phase n-↑(quota n))%101).toNat

def encode (menus : List Bool → Menu) (last : List Bool → Nat) (s : List Bool → Bool) :
    Encoding where
  left := left
  right := ⟨[false],by decide⟩
  start w := -↑(width (last w))
  data w := List.ofFn fun i : Fin (width (last w)+2) =>
    launchRow (menus w) (last w) (s w) (-↑(width (last w))+↑i.val)

theorem budget (n : Nat) :
    99569+1071028*n≤width n ∧ width n≤99669+1071028*n := by
  unfold width quota anchor period
  omega

theorem aligned (n : Nat) : (phase n-↑(width n))%101=0 := by
  unfold width
  omega

theorem left_read (n : Nat) : left.read n=bit (-1-↑n) := by
  simp only [Period.read,left,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  exact bit.same (by omega)

theorem fixed (m : Menu) (n : Nat) (s : Bool) (i : Int) (l : i< -↑(width n)) :
    launchRow m n s i=left.read (-↑(width n)-i-1).toNat := by
  have g : Base (launchRow m n s) (-↑(quota n)) (phase n) := by
    have p := (installedRow m n s).1.past
    rwa [quota,show -(↑(8800+7*anchor n:Nat):Int)= -8800-7*↑(anchor n) by omega]
  have h : quota n≤width n := by unfold width;omega
  rw [g _ (by omega),left_read]
  exact bit.same (by have := aligned n;omega)

attribute [local irreducible] width
theorem loadedRow (menus : List Bool → Menu) (last : List Bool → Nat)
    (s : List Bool → Bool) (w : List Bool) :
    (encode menus last s).row w=launchRow (menus w) (last w) (s w) := by
  funext i
  rw [Encoding.row]
  simp only [encode,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · exact (fixed _ _ _ _ (by assumption)).symm
  split
  · rw [show -(↑(width (last w)):Int)+↑(i- -↑(width (last w))).toNat=i by omega]
  have h : 1<i := by omega
  simp [Period.read,launchRow,show ¬i<0 by omega,show i≠0 by omega,show i≠1 by omega]

theorem changeBit (m : Menu) (n : Nat) :
    Mast.flip (launchRow m n false) 0=launchRow m n true := by
  funext i
  by_cases h : i=0
  · simp [Mast.flip,launchRow,h]
  simp [Mast.flip,launchRow,h]

theorem cost (menus : List Bool → Menu) (last : List Bool → Nat)
    (s : List Bool → Bool) (w : List Bool) :
    ((encode menus last s).data w).length≤99671+1071028*last w := by
  rw [encode]
  simp only [List.length_ofFn]
  have := budget (last w)
  omega

end Rule30.HiddenTile.Oak
