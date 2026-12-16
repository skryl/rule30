import Rule30.PentaSpliceGlintScan

/-! A real alias. In the low-mode low-wire case the positive
word occurs at exactly the positive location and phase. The
cursor reaches a different location in that case. -/
namespace Rule30.Penta.Splice.Glint
open Packet Rule30.Plan.Packed
open Center.Reverse (word)
set_option Elab.async false
variable {z : Tape} {i : Nat} {x : Row} {d : Bool}

def contact (p c : Bool) : Nat := if result p c then 18 else 2
def choice (p c : Bool) : Int := if p then (if c then -12 else -11) else -14

theorem select (p c e : Bool) : (plan p c e).seat 26=choice p c := by
  cases p <;> cases c <;> cases e <;> decide +kernel

private def route13 (p b d c : Bool) :=
  Stride.parse (Splice.proof p b d c)[0]!.2

set_option maxHeartbeats 2000000 in
private theorem checked (p b e d c : Bool) :
    let a := start p b e d c
    let ds := route13 p b d c
    Stride.elapsed ds=13 ∧
      Stride.checkSteps (evolve a 13) 78 (size b d) a ds=true ∧
      agree 5 (evolve a 13 >>> 73) (contact p c)=true := by
  cases p <;> cases b <;> cases e <;> cases d <;> cases c <;> decide +kernel

theorem raw (h : z.live x i d) (c : Bool) :
    word (run (edit x c) 13) (-12) 5=contact (z.code i).1 c := by
  obtain ⟨q,a,b⟩ := checked (z.code i).1 (z.code i).2 (z.code (i+1)).2 d c
  have r := Stride.sound (patched h c) a
  rw [q] at r
  let v := start (z.code i).1 (z.code i).2 (z.code (i+1)).2 d c
  have near : Has (run (edit x c) 13) (-12) 5 (evolve v 13 >>> 73) := by
    intro j l
    rw [Nat.testBit_shiftRight,r _ (by omega)]
    congr 1
    omega
  have e := near.replace (Nat.le_refl _) b
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases l : j<5
  · rw [Center.word_bit _ _ l,e j l]
  have v : contact (z.code i).1 c<2^5 := by unfold contact;split <;> decide
  have g := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt l)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) g),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v g)]

theorem location (z : Tape) (d : Bool) (i : Nat) :
    let m := run (z.begin d)
    let p := (z.code i).1
    let c := wire z d i
    let t := 65*i+26
    word (m t) (-12-27*↑i) 5=contact p c ∧
    walker.pointer m t=choice p c-27*↑i ∧
    walker.alarm m t=(p && c) := by
  dsimp only
  have e := normal z d
  refine ⟨?_,?_,?_⟩
  · have r := raw (z.runAt d i) (wire z d i)
    rw [wire,original (z.runAt d i),←run_add,
      show run (walk (z.begin d) i) (13+13)=fun j => run (z.begin d) (65*i+26) (j-27*↑i)
        from funext (position _ _ _), Chime.translated] at r
    exact r
  · rw [e.position i (by decide),seat,route,select]
  rw [e.report i (by decide)]
  exact Bool.and_true _

theorem decoy (h : (z.code i).1=false) (g : wire z d i=false) :
    let m := run (z.begin d)
    let t := 65*i+26
    word (m t) (-12-27*↑i) 5=18 ∧
    walker.pointer m t= -14-27*↑i ∧ walker.alarm m t=false := by
  have q := location z d i
  dsimp only at q
  rw [h,g] at q
  exact q

end Rule30.Penta.Splice.Glint
