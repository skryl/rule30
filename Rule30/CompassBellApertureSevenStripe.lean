import Rule30.CompassBellApertureSevenEdge

/-!
Replace a finite interval beginning at site 2 by raw data. Both
outside regions keep the same fixed spatial phase of the ether.
-/
namespace Rule30.Watched.Control.Seven.Edge

def seed (w : List Bool) : Row := fun i =>
  if i<1 then wall 0 i else (false::w)[(i-1).toNat]?.getD (wall 0 i)

theorem literal (w : List Bool) (j : Nat) (h : j<w.length) :
    seed w (2+↑j)=w[j] := by
  rw [seed,if_neg (by omega),show (2+↑j-(1:Int)).toNat=j+1 by omega,
    List.getElem?_cons_succ,List.getElem?_eq_getElem h]
  rfl

theorem leading (w : List Bool) : Live 0 (seed w) := by
  refine ⟨fun i h => if_pos (by omega),?_⟩
  rw [alarm_iff]
  exact fun h => Bool.noConfusion h.2

theorem clear (w : List Bool) (d : Nat) (i : Int) (h : (w.length:Int)+1+d<i) :
    run (seed w) d i=wall d i := by
  induction d generalizing i with
  | zero =>
    rw [run,seed,if_neg (by omega),List.getElem?_eq_none (by simp;omega)];rfl
  | succ n ih =>
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega),behind]

theorem empty : seed []=wall 0 := by
  funext i
  by_cases h : i<1
  · exact if_pos h
  by_cases e : i=1
  · subst i;rfl
  exact clear [] 0 i (by simp;omega)

def width (w : List Bool) := 15*(w.length/15+1)

theorem fits (w : List Bool) : w.length<width w := by unfold width;omega

def stripe : Encoding where
  left := code.left
  right := ⟨[false,true,true,true,true,false,true,true,true,false,true,false,true,true,false],
    by decide⟩
  start _ := 1
  data w := List.ofFn (fun i : Fin (width w) => seed w (1+↑i.val))

theorem encoded (w : List Bool) : stripe.row w=seed w := by
  funext i
  by_cases h : i<1
  · have a := congrFun (Seven.encoded w) i
    rw [Encoding.row,if_pos (show i<code.start w from h),row,left _ _ (by omega)] at a
    rw [Encoding.row,if_pos (show i<stripe.start w from h),seed,if_pos h]
    exact a
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [Encoding.row,if_neg (show ¬1+↑j<stripe.start w from h)]
  change (if z : (1+↑j-(1:Int)).toNat<(stripe.data w).length then
      (stripe.data w).get ⟨_,z⟩
    else stripe.right.read ((1+↑j-(1:Int)).toNat-(stripe.data w).length))=_
  have l : (stripe.data w).length=width w := List.length_ofFn
  rw [show (1+↑j-(1:Int)).toNat=j by omega]
  by_cases c : j<(stripe.data w).length
  · rw [dif_pos c]
    simp only [stripe,List.get_eq_getElem,List.getElem_ofFn]
  rw [dif_neg c,l]
  have hi := fits w
  have q : seed w (1+↑j)=wall 0 (1+↑j) := clear w 0 _ (by omega)
  rw [q]
  have a : ∀ k : Fin 15,stripe.right.read k.val=wall 0 (1+↑k.val) := by decide +kernel
  let k : Fin 15 := ⟨j%15,by omega⟩
  have e : stripe.right.read (j-width w)=stripe.right.read k.val := by
    unfold Period.read
    congr 1
    exact Fin.ext (show (j-width w)%15=(j%15)%15 by unfold width at *;omega)
  rw [e,a,wall,wall,show ((1+↑k.val:Int)%15).toNat=((1+↑j:Int)%15).toNat by
    dsimp [k];omega]

end Rule30.Watched.Control.Seven.Edge
