import Rule30.PentaKeelEdge

/-! Complementary words need only one different initial cell in the
entire suffix defining the observation. -/
namespace Rule30.Penta.Keel
open HiddenTile.Ivy.Fifo (Word)
open Sail (panel)
set_option Elab.async false

def invert (w : Word) := w.map (!·)
@[simp] theorem invertLength (w : Word) : (invert w).length=w.length := List.length_map _

variable {w : Word}

theorem saltChange (l : w≠[]) : salt (invert w)=(!salt w) := by
  rw [salt,salt,invert,List.getLast?_map]
  cases e : w.getLast? with
  | none => exact False.elim (l (List.getLast?_eq_none_iff.mp e))
  | some => rfl

theorem sameTape (l : w≠[]) : initial (invert w)=initial w := by
  simp [initial,saltChange l,invert,List.map_map,Function.comp_def]
  simp [List.getLast?_map,salt]
  cases e : w.getLast? with
  | none => exact False.elim (l (List.getLast?_eq_none_iff.mp e))
  | some b => simp

theorem sameWord (l : w≠[]) (r : Nat) (h : r<rank w.length) :
    want (invert w) r=want w r := by
  rw [want,want,invertLength,sameTape l]
  split
  · rfl
  rename_i z
  have g : r/2<(initial w).length := by
    unfold rank at h;rw [initial,List.length_map];omega
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem g]
  rfl

theorem commonLoad (l : w≠[]) (r : Nat) (h : r≤rank w.length) :
    load (invert w) r=load w r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [load,load,ih (by omega),sameWord l r h]

theorem commonEast (l : w≠[]) (i : Int) (h : edge w.length<i) :
    board (invert w) i=board w i := by
  have a := panel.periodic (load w (rank w.length)) _ 1 _ h
  rw [Nat.mul_one] at a
  rw [board,board,seed,seed,invertLength,load.eq_2,load.eq_2 w,
    commonLoad l _ (Nat.le_refl _)]
  split <;> split
  · rfl
  · exact a.symm
  · exact a
  · rfl

theorem opposite (l : w≠[]) :
    Rightmost (board (invert w)) (board w) (edge w.length) := by
  have a : board (invert w) (edge w.length)=(!salt w) := by
    have g := calibrated (invert w)
    rw [invertLength,saltChange l] at g
    exact g
  have b : board w (edge w.length)=salt w := calibrated w
  exact ⟨by rw [a,b];simp,commonEast l⟩

theorem invertKey (l : w≠[]) (i : Nat) : key (invert w) i=(!key w i) := by
  let t := slot (rank w.length) i
  have h := ((opposite l).after (32*t)).1
  change panel.after (board (invert w)) t (edge w.length)≠
    panel.after (board w) t (edge w.length) at h
  rw [board,board,panel.clock,panel.clock] at h
  rw [key,key,invertLength]
  exact Bool.eq_not_of_ne h

theorem invertCipher (l : w≠[]) (v : Word) (k : Nat) :
    cipher (invert w) k (invert v)=cipher w k v := by
  induction v generalizing k with
  | nil => rfl
  | cons b v ih =>
    change cipher (invert w) k ((!b)::invert v)=_
    rw [cipher,cipher,ih,invertKey l,Bool.not_xor_not]

theorem invertJob (l : w≠[]) (v : Word) (k n : Nat) :
    issued (invert w) k (invert v) n=issued w k v n := by
  rw [issued,issued,invertLength,invertCipher l]

end Rule30.Penta.Keel
