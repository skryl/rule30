import Rule30.PentaReedClock

/-! When no write is pending the one fresh cell is the current head. -/
namespace Rule30.Penta.Reed
open Rotor.Front.Pair.Compass.Queue (Panel)
open Veil
set_option Elab.async false

def token (p : CTS.Program) (m k : Nat) (M : Key) (w : List Bool) (r : Nat) :=
  pack p (face m k M w) r

theorem change_mode (p : CTS.Program) {m k r : Nat} {M : Key} {w : List Bool}
    (m0 : 0<m) (l : m≤k+w.length) (b : r<radix p) (g : r=0 → w≠[]) (d : Bool) :
    step p (token p m k M w r) d=update p (face m k M w) r d := by
  have a := clean m k r M w l g
  have f : empty (pack p (face m k M w) r)≠true := by
    intro u
    have h := (final_iff p m0 l (M:=M)).mp u
    exact g h.1 h.2
  rw [token,step,if_neg (live p m k _ M w m0 l),if_neg f,
    (decode p a b).1,(decode p a b).2]

variable (p : CTS.Program) (q : Panel) {m k s : Nat} {d : Bool} {w : List Bool}
local notation "M" => Veil.mask q m s

theorem pop_cell (m0 : 0<m) (l : m≤k+(d::w).length) (h : k<m → M k=d) :
    cell p q (q.stream s) (token p m k M (d::w) 0)=d := by
  have a := clean m k 0 M (d::w) l (by simp)
  obtain ⟨f,g,_⟩ := parse m k M (d::w) l
  obtain ⟨j,c⟩ := decode p a (positive p)
  have z := physical q m s k d w l h
  rw [head,readAt,f] at z
  rw [cell,address,token,if_neg (live p m k 0 M _ m0 l),c,if_pos rfl,j,f,
    pack,residue,if_pos rfl,g,shift _ _ _ _ l,
    again _ _ _ _ _ _ (by omega)]
  exact z

theorem pop (m0 : 0<m) (l : m≤k+(d::w).length) (h : k<m → M k=d) :
    let t := token p m k M (d::w) 0
    let u := token p m (k+1) M w (issue p k d).length
    step p t (cell p q (q.stream s) t)=u ∧ t<u := by
  dsimp only
  obtain ⟨a,b,_⟩ := parse m k M (d::w) l
  have e : k+(d::w).length=k+1+w.length := by simp;omega
  have f := (parse m (k+1) M w (by omega : m≤k+1+w.length)).2.1
  constructor
  · rw [pop_cell p q m0 l h,change_mode p m0 l (positive p) (by simp),
      update,if_pos rfl,a,front_digit _ _ _ _ _ l,pop_cost,token]
  · apply newer p ⟨_,_,_,_,l,rfl⟩ _ (by omega) (positive p)
    rw [←pop_cost m k M d w]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.pow_pos (by decide))
      (by unfold fee;split <;> decide))

end Rule30.Penta.Reed
