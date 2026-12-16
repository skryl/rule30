import Rule30.HiddenTileHollyApexSocket

/-! Fixed periodic exteriors for the four-cell port. A finite patch
includes the common preload and all four data positions. -/
namespace Rule30.TagRelay.Apex.Bank.Socket
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Birch (Exterior Returns)
open Fir (view)
set_option maxRecDepth 2600
set_option maxHeartbeats 8000000

def base (y : Row) (v : Nibble) := board y (fun _ => false) v
def bits (v : Nibble) := [a v,b v,c v,d v]
def select (w : List Bool) := label (w[0]?.getD false) (w[1]?.getD false)
  (w[2]?.getD false) (w[3]?.getD false)
def install (y : Row) (k p n : Nat) (l : 0<p) : Encoding where
  left := ⟨List.ofFn (fun i : Fin p => base y 0 (-1-↑(k+i.val))),by
    rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑k
  data w := List.ofFn (fun i : Fin (k+n) => base y (select w) (-↑k+↑i.val))

theorem select_bits (v : Nibble) : select (bits v)=v := by decide +revert +kernel

theorem left (y : Row) (v : Nibble) (j : Int) (l : j<0) : base y v j=base y 0 j :=
  unchanged _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem right (y : Row) (v : Nibble) (j : Int) (l : 1980≤j) :
    base y v j=false := by
  rw [base,board,view,seed,if_neg (by omega),if_neg (by omega)]

theorem unfoldRow {k p n : Nat} (w : 1980≤n) {y : Row} (l : 0<p) (h : Exterior (base y 0) k p)
    (v : Nibble) : (install y k p n l).row (bits v)=base y v := by
  funext j
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,select_bits]
  split
  · rename_i r
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [h.read l,show (-1:Int)-↑(k+(-↑k-j-1).toNat)=j by omega]
    exact (left _ _ _ (by omega)).symm
  split
  · rw [show -(↑k:Int)+↑(j- -↑k).toNat=j by omega]
  rw [right _ _ _ (by omega),Period.read]
  simp

theorem fromReturn (y : Row) (n : Nat) (h : 0<n)
    (g : Returns (view (base y 0) (-1)) delay n) :
    ∃e : Encoding,∀v : Nibble,e.row (bits v)=base y v := by
  obtain ⟨k,p,l,_,s⟩ := g.exterior h
  refine ⟨install y (k+1) p 1980 l,fun v => unfoldRow (by decide) l ?_ v⟩
  intro j
  have u := s j
  rw [view,view,show (-1:Int)+(-1-↑(k+j+p))= -1-↑(k+1+j+p) by omega,
    show (-1:Int)+(-1-↑(k+j))= -1-↑(k+1+j) by omega] at u
  exact u

theorem shiftEncoding : ∃e : Encoding,∀v : Nibble,e.row (bits v)=base control v := by
  apply fromReturn control period (by decide)
  have g : Stores (run (base control 0) delay) 0 := enters _ _ _
  have z := advance (ready g)
  intro j l
  rw [Fir.view_run,Fir.view_run,view,view,run_add]
  exact (z.base _ (by omega)).trans (g.base _ (by omega)).symm

theorem gateEncoding : ∃e : Encoding,∀v : Nibble,e.row (bits v)=base Gate.control v := by
  apply fromReturn Gate.control Gate.period (by decide)
  have g : Gate.Loaded (run (base Gate.control 0) delay) 0 := enters _ _ _
  have z := Gate.advance (Gate.ready g)
  intro j l
  rw [Fir.view_run,Fir.view_run,view,view,run_add]
  exact (z.base _ (by omega)).trans (g.base _ (by omega)).symm

end Rule30.TagRelay.Apex.Bank.Socket
