import Rule30.PentaLeverSignal

/-! Both programs use the same two periodic tails. Each payload bit
sets one full 8,280-cell packet, independent of the control setting. -/
namespace Rule30.HiddenTile.Balance.Lever
open Pace
set_option Elab.async false

def patch (a : Bool) (k : Nat) (w : List Bool) :=
  List.ofFn fun i : Fin (launch k w.length+234-base k w.length).toNat =>
    panel a k w (base k w.length+↑i.val)

def code (a : Bool) (k : Nat) : Encoding where
  left := Station.code.left
  right := Station.code.right
  start := fun w => base k w.length
  data := patch a k

theorem unchanged (a : Bool) (k : Nat) (w : List Bool) (i : Int)
    (hi : i<launch k w.length ∨ launch k w.length+234≤i) :
    panel a k w i=board k w i := by
  rw [panel]
  split
  · rfl
  rename_i h
  rw [source,board,if_neg h]
  split
  · rfl
  rw [raw,if_neg (by omega),if_neg (by omega),header,if_neg (by omega),if_neg (by omega)]

theorem effective (a : Bool) (k : Nat) (w : List Bool) : (code a k).row w=panel a k w := by
  funext i
  have e : (Balance.code k).row w i=board k w i := congrFun (encoded k w) i
  have g : base k w.length≤launch k w.length := by unfold launch port base;omega
  rw [Encoding.row] at e ⊢
  dsimp only [code,Balance.code] at e ⊢
  split
  · rename_i h
    rw [if_pos h] at e
    rw [e,unchanged _ _ _ _ (Or.inl (by omega))]
  rename_i h
  rw [if_neg h] at e
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show base k w.length+↑(i-base k w.length).toNat=i by omega]
  rename_i l
  simp only [patch,List.length_ofFn] at l ⊢
  simp only [Balance.patch,List.length_ofFn] at e
  rw [dif_neg l] at e
  rw [e,unchanged _ _ _ _ (Or.inr (by omega))]

theorem packet (a : Bool) (k : Nat) (u v : List Bool) (b : Bool) :
    Strip (panel a k (u++b::v)) (position k (u++b::v).length (u.length+1)) 8280 (block b) := by
  intro i hi
  rw [unchanged _ _ _ _ (Or.inl (by unfold position;omega)),←encoded]
  exact Balance.packet k u v b i hi

theorem length (a : Bool) (k : Nat) (w : List Bool) :
    (patch a k w).length=604+29700*w.length+5304*k := by
  rw [patch,List.length_ofFn]
  unfold launch port base time;omega

end Rule30.HiddenTile.Balance.Lever
