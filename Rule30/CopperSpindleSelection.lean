import Rule30.CopperSpindleFrame

/-! The second selection erases all variable blocks. It keeps the full lamp train exactly when the generated offset has the right parity. -/
namespace Rule30.Copper.Spindle
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (machine)
set_option Elab.async false

theorem alignment (w : Word) :
    (sub (left w)).length=8*slot w+(if active w then 2 else 22) := by
  have := bound w.length
  rw [leftSize,active,slot]
  split <;> simp_all only [decide_eq_true_eq,not_false_eq_true] <;> omega

theorem lampAt (w : Word) (i : Nat)
    (l : (sub (left w)).length≤8*i+4)
    (k : 8*i+4<(sub (left w)).length+(sub (field w)).length) :
    (sub (field w))[8*i+4-(sub (left w)).length]?=some (active w) := by
  rw [field,blocks] at k ⊢
  rw [width] at k
  rw [repeated _ _ _ (by omega)]
  change lamp[(8*i+4-(sub (left w)).length)%lamp.length]?=some (active w)
  rw [lampSize]
  have g := alignment w
  cases e : active w
  · rw [e,if_neg (by decide)] at g
    rw [show (8*i+4-(sub (left w)).length)%8=6 by omega];rfl
  rw [e,if_pos rfl] at g
  rw [show (8*i+4-(sub (left w)).length)%8=2 by omega];rfl

theorem lit (w : Word) (i : Nat) (h : i<48*scale w.length) :
    (sub (deck w))[8*i+4]?=some (if (sub (left w)).length≤8*i+4 ∧
      8*i+4<(sub (left w)).length+(sub (field w)).length then active w else false) := by
  have g := deckSize w
  rw [deck,add,add] at g ⊢
  rw [List.length_append,List.length_append] at g
  by_cases k : 8*i+4<(sub (left w)).length+(sub (field w)).length
  · rw [List.getElem?_append_left (by rw [List.length_append];omega)]
    by_cases l : (sub (left w)).length≤8*i+4
    · rw [List.getElem?_append_right l,lampAt w i l k,if_pos ⟨l,k⟩]
    rw [List.getElem?_append_left (by omega),if_neg (by omega)]
    exact (border _ _).2 (8*i+4) (by exact Nat.lt_of_not_ge l) (by omega)
  rw [List.getElem?_append_right (by rw [List.length_append];omega),
    List.length_append,if_neg (by omega)]
  have p := leftSize w
  have q := fieldSize w
  have := bound w.length
  apply (border _ _).2
  · change _ < (sub (right w)).length;omega
  omega

theorem selects (w : Word) (i : Nat) (h : i<48*scale w.length) :
    (sub (deck w))[8*i+4]?=(strip w)[i]? := by
  rw [lit w i h,alignment,fieldSize,strip]
  by_cases k : i<slot w+8*scale w.length
  · rw [List.getElem?_append_left (by rw [List.length_append,size,List.length_replicate];omega)]
    by_cases l : i<slot w
    · rw [List.getElem?_append_left (by rw [size];omega),z,
        List.getElem?_replicate,if_pos l]
      cases active w <;> simp <;> omega
    rw [List.getElem?_append_right (by rw [size];omega),size,
      List.getElem?_replicate,if_pos (show i-slot w<8*scale w.length by omega)]
    cases active w <;> simp <;> omega
  rw [List.getElem?_append_right (by rw [List.length_append,size,List.length_replicate];omega),
    List.length_append,size,List.length_replicate,z,List.getElem?_replicate,if_pos (show i-(slot w+8*scale w.length)<40*scale w.length-slot w by omega)]
  cases active w <;> simp <;> omega

theorem scans (w : Word) :
    (machine P).state (input w) 4=(false,sub (strip w)) := by
  rw [show 4=1+3 by rfl,Weave.Machine.advance,show (machine P).state (input w) 1=(false,sub (deck w)) from load _]
  exact Track.progression P _ 8 1 _ rfl (deckSize w) _ (stripSize w) (selects w)

end Rule30.Copper.Spindle
