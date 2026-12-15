import Rule30.HiddenTileElmVeto

/-! A fixed physical sensor. The installation includes site zero
in its patch, with the same undisturbed phase at that site for
all programs, selectors and lengths. -/
namespace Rule30.HiddenTile.Elm
open Fir (view)
open Ash (period)
open Oak (Menu Strike)
open Rotor.Front.Pair.Compass (bit)

def center (n : Nat) := (-(site (finish n))).toNat
def board (m : Menu) (n : Nat) (s : Bool) := view (start m n s) (site (finish n))
def code (menus : List Bool → Menu) (last : List Bool → Nat)
    (selectors : List Bool → Bool) : Encoding where
  left := Oak.left
  right := ⟨[false],by decide⟩
  start _ := 0
  data w := List.ofFn fun i : Fin (center (last w)+2) =>
    board (menus w) (last w) (selectors w) i.val
def rack (x : Row) (n i : Nat) := Oak.tape (view x (center n)) i
def occupied (x : Row) (n i : Nat) := Cedar.occupied (rack x n i)
def veto (x : Row) (n k d j : Nat) :=
  Alder.change x (period*k+(8642+d)) (↑(center n)-8696+↑j)

variable {x : Row} {m : Menu} {n k i t d j : Nat} {s : Bool}

theorem length_bound (n : Nat) : center n+2≤100227+1071028*n := by
  have a := range (finish n)
  unfold center
  unfold finish period at *
  omega

theorem centered (n : Nat) : (center n:Int)= -site (finish n) := by
  have z := range (finish n)
  unfold center
  omega

attribute [local irreducible] center

theorem external (m : Menu) (n : Nat) (s : Bool) (i : Int) (h : i<0) :
    board m n s i=Oak.left.read (0-i-1).toNat := by
  have v := (initial m n s).1.output.clock (u:=0) (j:=i) (by omega) (by omega)
  rw [Oak.left_read]
  exact v.trans (bit.same (by omega))

theorem prepared (menus : List Bool → Menu) (last : List Bool → Nat)
    (selectors : List Bool → Bool) (w : List Bool) :
    (code menus last selectors).row w=board (menus w) (last w) (selectors w) := by
  funext i
  rw [Encoding.row]
  simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · exact (external _ _ _ _ (by assumption)).symm
  split
  · rw [show (↑(i-0).toNat:Int)=i by omega]
  have h : 1<site (finish (last w))+i := by have := centered (last w);omega
  simp [Period.read,board,view,start,show ¬site (finish (last w))+i<0 by omega,
    show site (finish (last w))+i≠0 by omega,show site (finish (last w))+i≠1 by omega]

theorem original (m : Menu) (n : Nat) (s : Bool) :
    view (board m n s) (center n)=start m n s := by
  funext i
  rw [board,view,view,centered,show site (finish n)+(-site (finish n)+i)=i by omega]

theorem runBoard (m : Menu) (n : Nat) (s : Bool) :
    run (board m n s)=look (run (start m n s)) (finish n) := by
  funext u
  rw [board,Fir.view_run]
  rfl

theorem editBoard (m : Menu) (n : Nat) (s : Bool) (k d j : Nat) :
    veto (board m n s) n k d j=look (Oak.edit (start m n s) k d j) (finish n) := by
  funext u
  rw [veto,Oak.edit,look,Alder.change,Alder.change,runBoard,look,centered]
  split
  · rfl
  rw [←Fir.view_run (Mast.flip _ _) _ _,look]
  apply congrArg (fun z => run z (u-(period*k+(8642+d))))
  funext i
  simp only [Mast.flip,view,view,Mast.flip,show (i= -site (finish n)-8696+↑j)=
    (site (finish n)+i= -8696+↑j) by apply propext;omega]

theorem literal (m : Menu) (n : Nat) : Mast.flip (board m n false) (center n)=board m n true := by
  funext i
  rw [Mast.flip,board,board,view,view,centered]
  by_cases h : site (finish n)+i=0
  · rw [if_pos (by omega),h,(initial ..).2,(initial ..).2]
    rfl
  simp [start,h,show i≠ -site (finish n) by omega]

end Rule30.HiddenTile.Elm
