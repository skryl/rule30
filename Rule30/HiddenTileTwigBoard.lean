import Rule30.HiddenTileTwigTerm

/-! Fixed site zero, fixed exterior periods and a patch length
linear in the number of commands. Changing the input slot only
replaces the last eight cells of the patch. -/
namespace Rule30.HiddenTile.Twig
open Willow (Slot Test)
open Fir (view)
open Rotor.Front.Pair.Compass (bit)

def center (N : Nat) := loss N+(-Elm.site (finish N)).toNat
def board (f : Feed) (N : Nat) (i : Slot) (p : Test) :=
  view (row f N i p) (-↑(center N))
def code (f : List Bool → Feed) (N : List Bool → Nat) (i : List Bool → Slot) (p : Test) : Encoding where
  left := Oak.left
  right := ⟨[false],by decide⟩
  start _ := 0
  data w := List.ofFn fun k : Fin (center (N w)+8) => board (f w) (N w) (i w) p k.val

theorem length_bound (N : Nat) : center N+8≤158836+180539*N := by
  have h := Elm.range (finish N)
  unfold center loss
  unfold finish at *
  omega

theorem origin (N : Nat) : (center N:Int)=↑(loss N)-Elm.site (finish N) := by
  have h := Elm.range (finish N)
  unfold center
  omega

attribute [local irreducible] center

theorem original (f : Feed) (N : Nat) (i : Slot) (p : Test) :
    view (board f N i p) (center N)=row f N i p := by
  funext j
  rw [board,view,view]
  congr 1;omega

theorem runBoard (f : Feed) (N : Nat) (i : Slot) (p : Test) :
    run (board f N i p)=Elm.look (run (centered (row f N i p) N)) (finish N) := by
  funext u j
  rw [board,Fir.view_run,Elm.look,centered,Fir.view_run,view,view,view,origin]
  congr 1;omega

theorem measured (f : Feed) (N : Nat) (i : Slot) (p : Test) :
    Recorded (run (board f N i p)) N (p (state f 0 i N)) := by
  rw [runBoard]
  exact record (placed f N i p).output.station

theorem external (f : Feed) (N : Nat) (i : Slot) (p : Test) (j : Int) (h : j<0) :
    board f N i p j=Oak.left.read (0-j-1).toNat := by
  have v := (placed f N i p).output.clock (u:=0) (j:=j) (by omega) (by omega)
  rw [Oak.left_read]
  rw [←runBoard] at v
  exact v.trans (bit.same (by omega))

theorem prepared (f : List Bool → Feed) (N : List Bool → Nat) (i : List Bool → Slot) (p : Test)
    (w : List Bool) :
    (code f N i p).row w=board (f w) (N w) (i w) p := by
  funext j
  rw [Encoding.row]
  simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · exact (external _ _ _ _ _ (by assumption)).symm
  split
  · rw [show (↑(j-0).toNat:Int)=j by omega]
  simp [Period.read,board,view,row,fill,show ¬-(↑(center (N w)):Int)+j<0 by omega,
    Willow.blank (i w) (j:=(-(↑(center (N w)):Int)+j).toNat) (by omega)]

theorem replacement (f : Feed) (N : Nat) (i i' : Slot) (p : Test) (j : Int)
    (h : j<center N ∨ ↑(center N)+8≤j) : board f N i p j=board f N i' p j := by
  rw [board,board,view,view,row,row,fill,fill]
  split
  · rfl
  rw [Willow.blank i (by omega),Willow.blank i' (by omega)]

end Rule30.HiddenTile.Twig
