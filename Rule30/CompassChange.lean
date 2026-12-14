import Rule30.CompassWhole

/-!
One site is enough to change the next three-cell read. This
comparison is separate from the unedited infinite scanner.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake
open Ruler
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

def change (s : Nat) := evolve (evolve (prepend s) 953 ^^^ (1 <<< 1977)) 1681

theorem compareWord {x : Row} {s : Nat} (h : Live x) (p : Packed x 0 s) :
    let y := run x 953
    let z := applyBit y 296 (!(y 296))
    Live (run z 1681) ∧ Packed (run z 1681) 0 (change s) := by
  refine ⟨(h.test 0 _).2,?_⟩
  have m := packed_step (h.prepend p) 953
  apply packed_step (j:= -1681) (t:=1681) (s:=evolve (prepend s) 953 ^^^ (1 <<< 1977))
  intro i
  rw [Nat.testBit_xor,Nat.testBit_shiftLeft]
  have e : run x 953 (-1681+i)=(evolve (prepend s) 953).testBit i := m i
  rw [←e,applyBit]
  by_cases k : i=1977
  · subst i
    rw [if_pos (by decide),show (decide (1977≤1977) && (1:Nat).testBit (1977-1977))=true by decide]
    simp
  rw [if_neg (by omega)]
  have eq : (decide (1977≤i) && (1:Nat).testBit (i-1977))=false := by
    by_cases e : i<1977
    · rw [decide_eq_false (by omega : ¬1977≤i),Bool.false_and]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1<2^1 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))),Bool.and_false]
  rw [eq,Bool.xor_false]

private theorem values :
    bitAt (startWord 0)=true ∧ bitAt (word 0 1)=true ∧
    bitAt (change (startWord 0))=false ∧ bitAt (startWord 3)=false := by
  decide +kernel

theorem influence :
    let x := input 0
    let y := applyBit (run x 953) 296 false
    run x 953 296=true ∧ run x 3587 296=true ∧
    run y 2634 296=false ∧ Live (run y 1681) ∧ run (input 3) 953 296=false := by
  have e := (physical (input_ok 0) (input_pack 0)).trans values.1
  obtain ⟨h,p⟩ := compareWord (input_ok 0) (input_pack 0)
  rw [e,Bool.not_true] at h p
  refine ⟨e,(measure 0 1).trans values.2.1,?_,h,
    (physical (input_ok 3) (input_pack 3)).trans values.2.2.2⟩
  rw [show 2634=1681+953 by decide,run_add _ 1681 953]
  exact (physical h p).trans values.2.2.1

end Rule30.Rotor.Front.Pair.Compass.Port.Wake
