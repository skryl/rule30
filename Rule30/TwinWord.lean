import Rule30.TwinMachine
import Rule30.RingCompile

/-! Only literal cells, complements and constants are needed at tick zero. -/
namespace Rule30.Twin
open RingScan RingScan.Carry

def image (u r s : Bool) : Nat → Bool
  | 7 => !u
  | 8 | 9 => u
  | 20 => r
  | 21 => !r
  | j => code ⟨true,true,!s⟩ j


variable (h e s : Tape) (v : Bool) {n k i : Nat}

theorem fixed (p : Program) (h e : Tape) (v : Bool) (n i : Nat)
    (f : ∀ k<n,i≠index k+7 ∧ i≠index k+20) :
    one p (early p h e) n v i=scan (seed p n v) i := by
  by_cases a : i<7 ∨ width n≤i
  · exact if_pos a
  obtain ⟨k,r,b,c,rfl⟩ := inside a
  have q := f _ b
  rw [one,edit_first _ _ b c,patch,if_neg (by omega),if_neg (by omega)]

theorem outer (p : Program) (h e : Tape) (v : Bool) (n i : Nat)
    (f : ∀ k<n,(i<index k+7 ∨ index k+9<i) ∧ (i<index k+20 ∨ index k+22<i)) :
    load p h e n v i=seed p n v i := by
  have z : ∀ r,r≤i → i≤r+2*1 →
      one p (early p h e) n v r=scan (seed p n v) r := by
    intro r a b
    apply fixed
    intro k u
    have := f k u
    omega
  have q := local_steps 1 i z
  change load p h e n v i=push (scan (seed p n v)) i at q
  rw [q,invert]

theorem head (a : i<7) (n : Nat) :
    boot h e s n v i=header v i := by
  rw [boot,outer,seed,if_pos a]
  intro k _
  unfold index;omega

theorem end_blank (a : width n≤i) : boot h e s n v i=false := by
  rw [boot,outer,raw_tail _ _ a]
  intro k b
  unfold width index at *
  omega

theorem nearby (t : Masks) (a : k<n) :
    let x := scan (seed (gates s) n v)
    x (index k+6)=false ∧ x (index k+7)=false ∧ x (index k+8)=false ∧
    x (index k+19)=false ∧ x (index k+20)=false ∧ x (index k+21)=true := by
  have r := report (gates s) t v a
  refine ⟨?_,r.xorB,?_,r.copied,r.operand,?_⟩
  · rw [(local_read _ t _ a (show 6<42 by decide)).1];rfl
  · rw [(local_read _ t _ a (show 8<42 by decide)).1];rfl
  rw [(local_read _ t _ a (show 21<42 by decide)).1,
    show 21+1=20+2 by rfl,through _ _ _ _ (by decide)]
  rfl

theorem raw_word (a : k<n) (u : i<42) :
    boot h e s n v (index k+i)=image (h k) (e k) (s k) i := by
  let t := early (gates s) h e
  let w := one (gates s) t n v
  let x := scan (seed (gates s) n v)
  have z := nearby s v t a
  have o (r : Nat) (b : r<42) (m : r≠7) (d : r≠20) : w (index k+r)=x (index k+r) := by
    unfold w x one
    rw [edit_first _ _ a b,patch,if_neg m,if_neg d]
  have b₇ : w (index k+7)=h k := by unfold w one;rw [edit_first _ _ a (by decide)];rfl
  have b₂₀ : w (index k+20)=e k := by unfold w one;rw [edit_first _ _ a (by decide)];rfl
  have s₇ := (raw_load (gates s) h e v a).1
  have s₂₀ := (raw_load (gates s) h e v a).2
  by_cases q : i=7 ∨ i=8 ∨ i=9 ∨ i=20 ∨ i=21 ∨ i=22
  · rcases q with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [boot,s₇];simp [gates,image]
    · change push w (index k+6+2)=_
      rw [push,b₇,o 6 (by decide) (by decide) (by decide),
        o 8 (by decide) (by decide) (by decide)]
      unfold x
      rw [z.1,z.2.2.1];simp [image]
    · change push w (index k+7+2)=_
      have e₉ : x (index k+9)=false := by
        unfold x
        rw [(local_read _ t _ a (show 9<42 by decide)).1];rfl
      rw [push,b₇,o 8 (by decide) (by decide) (by decide),
        o 9 (by decide) (by decide) (by decide),e₉]
      unfold x
      rw [z.2.2.1];simp [image]
    · rw [boot,s₂₀];simp [gates,image,Op.diff]
    · change push w (index k+19+2)=_
      rw [push,b₂₀,o 19 (by decide) (by decide) (by decide),
        o 21 (by decide) (by decide) (by decide)]
      unfold x
      rw [z.2.2.2.1,z.2.2.2.2.2];simp [image]
    · change push w (index k+20+2)=_
      have e₂₂ : x (index k+22)=true := by
        unfold x
        rw [(local_read _ t _ a (show 22<42 by decide)).1,
          show 22+1=20+3 by rfl,through _ _ _ _ (by decide)]
        rfl
      rw [push,b₂₀,o 21 (by decide) (by decide) (by decide),
        o 22 (by decide) (by decide) (by decide),e₂₂]
      unfold x
      rw [z.2.2.2.2.2];simp [image,code]
  rw [boot,outer,raw_cell _ _ a u]
  · unfold gates
    simp [image,show i≠7 by omega,show i≠8 by omega,show i≠9 by omega,show i≠20 by omega,
      show i≠21 by omega]
  intro l _
  unfold index
  omega

end Rule30.Twin
