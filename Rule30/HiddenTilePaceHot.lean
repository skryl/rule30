import Rule30.HiddenTilePaceCheck
import Rule30.HiddenTilePaceCold

/-!
The same set of incoming prefixes crosses each piece. The true lower
arrival time depends on the sequence encountered by this pulse.
-/
namespace Rule30.HiddenTile.Pace
open Ruler (frame)

def Hot (x : Row) (j : Int) (bs : List Piece) := Cold x j 0 bs ∧ seam.On x j

variable {x : Row} {j : Int} {b : Piece} {bs : List Piece}

set_option maxHeartbeats 2500000 in
theorem align (b : Piece) : ∀ i : Fin seam.count,
    i.val<(table b 0).count ∧
    (table b 0).width i.val=span b+seam.width i.val ∧
    (table b 0).value i.val=2^(span b)*seam.value i.val+body b 0 := by
  cases b <;> decide +kernel

theorem Hot.enter (h : Hot x j (b::bs)) :
    Cold x (j-↑(span b)) (phase b) bs ∧ (table b 0).On x (j-↑(span b)) := by
  obtain ⟨c,i,hi,w⟩ := h
  rw [Cold,Nat.zero_add] at c
  obtain ⟨l,f,g⟩ := align b ⟨i,hi⟩
  dsimp only at l f g
  refine ⟨c.2,i,l,?_⟩
  rw [f,g]
  exact join c.1 w (parts b 0).1

theorem Hot.strip (h : Hot x j (b::bs)) (t : Nat) (ht : t≤cost b) :
    Cold (frame x t) (j-↑(span b)) (phase b+t) bs ∧
      (table b t).On (frame x t) (j-↑(span b)) := by
  induction t with
  | zero => rw [Ruler.origin,Nat.add_zero];exact h.enter
  | succ t ih =>
    obtain ⟨c,i,hi,w⟩ := ih (by omega)
    have z := List.all_eq_true.mp (checked b t ht) i (List.mem_range.mpr hi)
    rw [Book.test,Bool.and_eq_true,decide_eq_true_eq] at z
    exact ⟨c.next (w.trim z.1.1 z.1.2),Book.sound z.2 w⟩

theorem Hot.next (h : Hot x j (b::bs)) : Hot (frame x (cost b)) (j-↑(span b)) bs := by
  obtain ⟨c,g⟩ := h.strip _ (Nat.le_refl _)
  have e : table b (cost b)=seam := by cases b <;> rfl
  rw [e] at g
  exact ⟨c.phase_eq (reset b),g⟩

theorem Hot.bottom (h : Hot x j (b::bs)) (t : Nat) (ht : t<cost b) :
    frame x t (j-↑(width (b::bs)))=lane false (t+offset (b::bs)) 0 := by
  obtain ⟨c,i,hi,w⟩ := h.strip t (by omega)
  have z := List.all_eq_true.mp (checked b t ht) i (List.mem_range.mpr hi)
  rw [Book.test,Bool.and_eq_true,decide_eq_true_eq] at z
  rw [width,offset,show j-↑(span b+width bs)=j-↑(span b)-↑(width bs) by omega,
    show t+(phase b+offset bs)=phase b+t+offset bs by omega]
  exact c.bottom (w.trim z.1.1 z.1.2)

def roll (p : Nat) : Nat → Nat
  | 0 => p
  | t+1 => tick (roll p t)

set_option maxHeartbeats 3000000 in
theorem terminal : ∀ i : Fin seam.count, ∀ t : Fin 10,
    2*t.val<seam.width i.val ∧
      (roll (seam.value i.val) t.val).testBit 0=
        (if t.val=9 then false else lane false t.val 0) := by
  decide +kernel

theorem endBit (h : seam.On x j) (t : Nat) (ht : t≤9) :
    frame x t j=(if t=9 then false else lane false t 0) := by
  obtain ⟨i,hi,w⟩ := h
  have g (k : Nat) : Strip (frame x k) j (seam.width i-2*k) (roll (seam.value i) k) := by
    induction k with
    | zero => rw [Ruler.origin];exact w
    | succ k ih =>
      rw [show seam.width i-2*(k+1)=seam.width i-2*k-2 by omega]
      exact ih.next
  obtain ⟨l,r⟩ := terminal ⟨i,hi⟩ ⟨t,by omega⟩
  dsimp only at l r
  simpa only [Int.natCast_zero,Int.add_zero] using ((g t 0 (by omega)).trans r)

theorem Hot.read (h : Hot x j bs) (t : Nat) (ht : t≤ticks bs+9) :
    frame x t (j-↑(width bs))=
      (if t=ticks bs+9 then false else lane false (t+offset bs) 0) := by
  induction bs generalizing j x t with
  | nil =>
    simp only [width,ticks,offset,Nat.add_zero,Nat.zero_add,Int.natCast_zero,Int.sub_zero]
    exact endBit h.2 t ht
  | cons b bs ih =>
    by_cases u : t<cost b
    · rw [if_neg (by rw [ticks];omega)]
      exact h.bottom t u
    rw [ticks] at ht ⊢
    have g := ih h.next (t-cost b) (by omega)
    rw [←Ruler.add,show cost b+(t-cost b)=t by omega,
      show j-↑(span b)-↑(width bs)=j-↑(span b+width bs) by omega] at g
    have p := reset b
    rw [width,offset,g,lane,lane,clock,clock,
      show (t-cost b+offset bs)%17=(t+(phase b+offset bs))%17 by omega]
    split <;> split <;> first | rfl | omega

end Rule30.HiddenTile.Pace
