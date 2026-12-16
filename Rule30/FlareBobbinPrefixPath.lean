import Rule30.FlareBobbinPrefix

/-! Check every exterior bit while narrowing the certified window. At most five packed words remain at any one date on these two tests. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Prefix

open ForwardLoom.Bobbin.Fifo (Digit Tape scan load letters)
open Pulse (Word)
open Center (word_bit)
open Center.Reverse (short crop)
set_option Elab.async false
variable {x : Row} {a : Int} {b : Bool} {i t j n : Nat}

open Center.Masks (word_next)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private theorem kept {y : Nat} {w : List Nat} (h : y∈w) : y∈clean w := by
  induction w with
  | nil => contradiction
  | cons z zs ih =>
    rw [List.mem_cons] at h
    rw [clean]
    split
    · rename_i g
      exact ih (h.elim (fun a => by rwa [a]) id)
    rw [List.mem_cons]
    exact h.imp_right ih

def states (b : Bool) : Nat → List Nat
  | 0 => [key b]
  | i+1 =>
      let w := width b i
      let r := width b (i+1)
      clean ((states b i).flatMap fun y =>
        [(pass w (west i) false y)%2^r,(pass w (west i) false (y+2^w))%2^r])

private theorem edges (b : Bool) : ∀ i : Fin (stop b),
    (states b i.val).all (fun y => y.testBit 0==bit (west i.val))=true := by
  cases b <;> decide +kernel

theorem nextWord (x : Row) (a : Int) (w : Nat) :
    Center.Reverse.word x a (w+1)=Center.Reverse.word x a w ∨
    Center.Reverse.word x a (w+1)=Center.Reverse.word x a w+2^w := by
  have g := short x a (w+1)
  rw [Nat.pow_succ] at g
  have f := crop x a w
  let y := Center.Reverse.word x a (w+1)
  rcases Nat.lt_or_ge y (2^w) with l|l
  · exact .inl ((Nat.mod_eq_of_lt l).symm.trans f)
  have u : y-2^w<2^w := by unfold y;omega
  have v := Nat.mod_eq_of_lt u
  have z : y%2^w=y-2^w := by
    conv => lhs;rw [←Nat.sub_add_cancel l,Nat.add_mod_right]
    exact v
  exact .inr (by unfold y at z;omega)

theorem Preset.path (h : Preset x a b) (l : i≤stop b) :
    Base (run x i) a (west i) ∧ Center.Reverse.word (run x i) a (width b i) ∈ states b i := by
  induction i with
  | zero => exact ⟨h.1,by rw [states,run,h.2];simp⟩
  | succ i ih =>
    obtain ⟨e,q⟩ := ih (by omega)
    have u := List.all_eq_true.mp (edges b ⟨i,by omega⟩) _ q
    dsimp only at u
    have r : 0<width b i := by cases b <;> simp [width,stop] at l ⊢ <;> omega
    rw [beq_iff_eq,word_bit _ _ r,Int.natCast_zero,Int.add_zero] at u
    constructor
    · have z := e.next (d:=false) (.inr (.inr u))
      rw [back,if_neg (by decide),Int.sub_zero,Int.sub_zero,
        show west i+39=west (i+1) by unfold west;omega] at z
      exact z
    have d : run x i (a-1)=bit (west i-1) := by
      rw [e _ (by omega),show west i+(a-1-a)=west i-1 by omega]
    have v := word_next (run x i) (a-1) (width b i)
    rw [Int.sub_add_cancel,d] at v
    have w : width b (i+1)≤width b i := by unfold width;split <;> omega
    rw [←Port.shrink _ _ _ _ w,run,v,states]
    apply kept
    rw [List.mem_flatMap]
    refine ⟨_,q,?_⟩
    change pass (width b i) (west i) false
      (Center.Reverse.word (run x i) a (width b i+1))%2^(width b (i+1)) ∈ _
    rcases nextWord (run x i) a (width b i) with g|g <;> rw [g] <;> simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Prefix
