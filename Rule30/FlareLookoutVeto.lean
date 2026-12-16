import Rule30.FlareLookoutControl

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
open Center.Reverse (word short crop)
open Center (word_bit)
set_option Elab.async false

/-- Inspect only the current mode to select one diagnostic site.
The unedited run never calls this operation. -/
def contact (x : Row) : Int := if x 110 then 109 else 111
def veto (x : Row) : Row := fun i => if i=contact x then !(x i) else x i

variable {x : Row} {t : Nat}

theorem sites (x : Row) : contact x=109 ∨ contact x=111 := by
  unfold contact;split <;> simp

theorem isolated (x : Row) (i : Int) : veto x i≠x i ↔ i=contact x := by
  rw [veto];split
  · rename_i g;simp [g]
  simp_all

theorem wordSplit (x : Row) : word x 103 8 =
    word x 103 6+64*(x 109).toNat+128*(x 110).toNat := by
  simp only [word]
  change _ = _+64*(x (103+1+1+1+1+1+1)).toNat+128*(x (103+1+1+1+1+1+1+1)).toNat
  omega

theorem form : Ready x ↔ Base x 103 141 ∧ word x 103 6=44 ∧
    (x 109=true ∨ x 110=true) := by
  rw [ready,wordSplit]
  have := short x 103 6
  cases a : x 109 <;> cases b : x 110 <;> simp [Bool.toNat] <;> omega

theorem intact (h : Ready x) : Ready (veto x) := by
  have f := form.mp h
  have q (i : Int) (l : i<109) : veto x i=x i :=
    if_neg (by have := sites x;omega)
  rw [form]
  refine ⟨fun i l => (q i (by omega)).trans (f.1 i l),?_,?_⟩
  · rw [←f.2.1]
    simp (disch := decide) only [word,q]
  cases r : x 110
  · left
    have u := f.2.2
    simp [r] at u
    simp [veto,contact,r,u]
  right
  simp [veto,contact,r]

theorem cancel (p : choose x=true) : choose (veto x)=false := by
  cases r : x 110 <;> simp [choose,op,veto,contact,r] at p ⊢ <;> simp_all

theorem vetoed (h : Ready x) (p : fired (run x 11)) :
    Ready (veto x) ∧ ¬fired (run (veto x) 11) ∧ Ready (run (veto x) 11) := by
  have z := intact h
  have q : ¬fired (run (veto x) 11) := by
    rw [fired,applyOp h] at p
    rw [fired,applyOp z,cancel p]
    decide
  exact ⟨z,q,reset z q⟩

theorem noneBefore (h : Ready x) (b : t<216) : ¬lit (run x t) := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    by_cases g : fired (run x 11)
    · exact (report h g).2 _ b
    by_cases u : t<11
    · exact quiet h (by omega)
    have z := ih (t-11) (by omega) (reset h g) (by omega)
    rw [←run_add,Nat.add_sub_of_le (by omega)] at z
    exact z

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
