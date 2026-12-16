import Rule30.PentaReedPop

/-! Each bit of an appendant gets one appointment on its own tap.
The next appointment uses the updated time as its only state. -/
namespace Rule30.Penta.Reed
open Rotor.Front.Pair.Compass.Queue (Panel)
open Veil
open HiddenTile.Ivy.Fifo (Word table)
set_option Elab.async false

theorem target (p : CTS.Program) (k : Nat) (a : Bool) (u : Word) (d : Bool) (v : Word)
    (h : issue p k a=u++d::v) :
    pending p (k+1) (v.length+1)=d := by
  cases a with
  | false => simp [issue] at h
  | true =>
    change table p k=_ at h
    rw [pending,Nat.add_sub_cancel,h]
    simp only [List.length_append,List.length_cons,Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]

variable (p : CTS.Program) (q : Panel) {m k r s : Nat} {w : Word}
local notation "M" => Veil.mask q m s

theorem mask_cell (m0 : 0<m) (l : m≤k+w.length) (z : r≠0) (b : r<radix p) :
    cell p q (q.stream s) (token p m k M w r)=M (k+w.length) := by
  have a := clean m k r M w l (by omega)
  obtain ⟨_,f,g⟩ := parse m k M w l
  obtain ⟨j,c⟩ := decode p a b
  rw [cell,address,token,if_neg (live p m k r M _ m0 l),c,if_neg z,j,f,
    pack,residue,if_neg z,g,f,again _ _ _ _ _ _ (Nat.le_refl _)]
  exact measured q _ _ _ 1 0 l (by decide)

theorem push (m0 : 0<m) (l : m≤k+w.length) (d : Bool) (b : r+1<radix p)
    (h : pending p k (r+1)=d) :
    let t := token p m k M w (r+1)
    let u := token p m k M (w++[d]) r
    step p t (cell p q (q.stream s) t)=u ∧ t<u := by
  dsimp only
  obtain ⟨a,f,_⟩ := parse m k M w l
  have e : k+(w++[d]).length=k+w.length+1 := by simp;omega
  have g := (parse m k M (w++[d]) (by omega : m≤k+(w++[d]).length)).2.1
  constructor
  · rw [mask_cell p q m0 l (by omega) b,change_mode p m0 l b (by omega),
      update,if_neg (by omega),a,h,f,Nat.add_sub_cancel,token,append_cost _ _ _ _ _ l]
    simp [paint,digit,drop]
  · apply newer p ⟨_,_,_,_,l,rfl⟩ _ (by omega) b
    rw [append_cost _ _ _ _ _ l]
    apply Nat.lt_add_of_pos_right
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (by simp [paint,digit];split <;> decide)

end Rule30.Penta.Reed
