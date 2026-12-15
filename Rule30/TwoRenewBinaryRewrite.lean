import Rule30.TwoRenewBinaryPatch

/-!
Exact arithmetic after one in-place modification. We read the ordinary
result from staggered sites, and read the revised word from the same
sites, before and after the one-cell edit.
-/
namespace Rule30.Two.Renewal.Binary
open Feedback.Five Feedback Recurrent Control

variable {x y : Row} {d c : Bool} {u v : Word}

theorem aligned (c : Bool) (w : Word) :
    result (amount c w) c=(!c).toNat+2*number w := by
  cases c <;> simp [result,amount] <;> omega

theorem Active.tap (h : Active x y c (u++d::v) c) :
    let p := place x u.length
    p (-1)=d ∧ run p 3 2=d ∧ run p 4 1=d ∧ flip p 1=(!d) := by
  obtain ⟨a,b,e⟩ := higher h.focus.first
  have z : ∀ b, active (neutral b)=false := by decide
  rw [z,Bool.xor_false] at b e
  exact ⟨a,b,e,by simp [flip,toggle,e]⟩

theorem Active.written (h : Active x y c (u++d::v) c) :
    newWord x u.length v.length=result (amount c (patched u d v)) c := by
  have g := h.scan
  rw [List.append_assoc,List.cons_append,no_carry] at g
  obtain ⟨r,t⟩ := g.prefix
  have p := h.revise
  rw [neutral_step] at p
  have e := p.same
  rw [List.length_append,List.length_singleton,leading] at e
  rw [newWord,(unit h.start).2,t.same,h.tap.2.2.2,e,aligned,patched,number_append,number]

theorem Active.changed (h : Active x y c (u++d::v) c) :
    let actual := value x (u++d::v).length
    let revised := newWord x u.length v.length
    let diff := 2^(u.length+1)
    if d then revised+diff=actual else actual+diff=revised := by
  dsimp only
  rw [h.written,h.read.2.1,aligned,aligned,patched,number_append,number_append,
    number,number,Nat.pow_succ]
  cases d <;> simp [Nat.mul_add] <;> omega

theorem Active.newZero (h : Active x y c (u++d::v) c) :
    (!leave x u.length v.length 7)=decide (newWord x u.length v.length=0) := by
  rw [h.written,←(decide_zero c (patched u d v) c).1]
  exact congrArg Bool.not (h.handoff.data 7 (by decide)).symm

theorem Active.sensitive (h : Active x y c (u++d::v) c) :
    (!leave x u.length v.length 7)≠zero x (u++d::v).length ↔
      c=true ∧ number u=0 ∧ number v=0 := by
  rw [h.newZero,h.written,h.probe.1,aligned,aligned,patched,
    number_append,number_append,number,number]
  have t : 0<2^u.length := Nat.pow_pos (by decide)
  have z : ∀ n, (!c).toNat+2*(number u+2^u.length*n)=0 ↔
      c=true ∧ number u=0 ∧ n=0 := by
    intro n
    have a : 2^u.length*n=0 ↔ n=0 := by
      rw [Nat.mul_eq_zero];omega
    cases c <;> simp <;> omega
  simp only [z]
  cases d <;> simp [Nat.mul_eq_zero]

end Rule30.Two.Renewal.Binary
