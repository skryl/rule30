import Rule30.HiddenTileHollyApexSextetAlarm

/-! One fixed pair of periodic exteriors works for all 64 inputs. -/
namespace Rule30.TagRelay.Apex.Bank.Sextet
open HiddenTile
open Birch (Exterior Returns)
open Fir (view)
set_option maxRecDepth 6500
set_option maxHeartbeats 5000000

def base := board (fun _ => false)
def select (w : List Bool) :=
  ((List.finRange 64).find? (fun v => bits v == w)).getD 0
def install (k p n : Nat) (l : 0<p) : Encoding where
  left := ⟨List.ofFn (fun i : Fin p => base 0 (-1-↑(k+i.val))),by
    rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑k
  data w := List.ofFn (fun i : Fin (k+n) => base (select w) (-↑k+↑i.val))

theorem select_bits (v : Six) : select (bits v)=v := by decide +revert +kernel

theorem left (v : Six) (j : Int) (l : j<0) : base v j=base 0 j :=
  unchanged _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem right (v : Six) (j : Int) (l : 1608≤j) : base v j=false := by
  rw [base,board,view,seed,if_neg (by omega),if_neg (by omega)]

theorem unfoldRow {k p n : Nat} (w : 1608≤n) (l : 0<p) (h : Exterior (base 0) k p)
    (v : Six) : (install k p n l).row (bits v)=base v := by
  funext j
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,select_bits]
  split
  · rename_i r
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [h.read l,show (-1:Int)-↑(k+(-↑k-j-1).toNat)=j by omega]
    exact (left _ _ (by omega)).symm
  split
  · rw [show -(↑k:Int)+↑(j- -↑k).toNat=j by omega]
  rw [right _ _ (by omega),Period.read]
  simp

private theorem tail (n i j : Nat) : Stream.take program i n=Stream.take program j n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => rw [Stream.take,Stream.take,ih (i+1) (j+1)];rfl

theorem same : Stream.tape program 1=Stream.tape program 0 := by
  funext j
  unfold Stream.tape Stream.prefixRow
  rw [tail _ 1 0]

theorem returns : Returns (view (base 0) (-1)) start period := by
  have h := visit (fun _ => false) 0 0
  have g := visit (fun _ => false) 0 1
  intro j l
  rw [Fir.view_run,Fir.view_run,view,view]
  exact (g.base _ (by omega)).trans ((congrFun same _).trans (h.base _ (by omega)).symm)

theorem encoding : ∃e : Encoding,∀v : Six,e.row (bits v)=base v := by
  obtain ⟨k,p,l,_,s⟩ := returns.exterior (by decide)
  refine ⟨install (k+1) p 1608 l,fun v => unfoldRow (by decide) l ?_ v⟩
  intro j
  have u := s j
  rw [view,view,show (-1:Int)+(-1-↑(k+j+p))= -1-↑(k+1+j+p) by omega,
    show (-1:Int)+(-1-↑(k+j))= -1-↑(k+1+j) by omega] at u
  exact u

theorem intrinsic :
    ∃e : Encoding,∀v : Six,
      let x := e.row (bits v)
      read x=bits v ∧
      (run x 679 472=true ↔ ∃i,atPop v i=[]) ∧
      (∀k, run x (arrival k+2115) sensor=run x 679 472) ∧
      (∀t,alarm x t ↔ (∃k,t=arrival k+2109) ∧ run x 679 472=true) ∧
      (∀n,(∃t,n≤t ∧ alarm x t) ↔ ∃i,atPop v i=[]) := by
  obtain ⟨e,h⟩ := encoding
  refine ⟨e,fun v => ?_⟩
  rw [h]
  exact ⟨pins _ _,early _ _,observed _ _,rolling _ _,repeated _ _⟩

end Rule30.TagRelay.Apex.Bank.Sextet
