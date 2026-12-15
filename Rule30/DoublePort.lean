import Rule30.DoublePortPhysical
import Rule30.CompassBorrowCarry

/-!
One-cell tests on the running port. Reversing the B ray changes
the difference on the C ray every 64 ticks. At the eight direct
phases it preserves the first C reading and reverses the next one.
-/
namespace Rule30.Double
open Ruler Rotor.Front.Pair.Compass
open Switch (Strip)

private theorem change {x : Row} {v : Nat} {j : Int} (a : Strip x j v) (k : Nat) :
    Strip (Switch.flip x (j+k)) j (v ^^^ (2^k:Nat)) := by
  intro i
  rw [Switch.flip,Nat.testBit_xor,Nat.testBit_two_pow,a]
  by_cases h : i=k
  · subst i
    simp
  simp [h,Ne.symm h,show j+↑i≠j+↑k by omega]

namespace Port
variable {x : Row} {j : Int} {u : Port}

theorem each (h : Strip x j u.code) (n : Nat) :
    frame x (64*n) (j+1)=(iterateSource next u n).p ∧
    frame x (64*n+27) j=(iterateSource next u n).q := by
  rw [add]
  exact current (later h n)

/-- The one-cell comparison is valid on any visit with any lower context. -/
theorem feedback (h : Strip x j u.code) (n : Nat) :
    let y := Switch.flip x (j+1)
    frame y (64*n) (j+1)=(!frame x (64*n) (j+1)) ∧
    (frame x (64*n+27) j ^^ frame y (64*n+27) j)=
      ((!direct u.a) ^^ decide (n%2=1)) := by
  have g : Strip (Switch.flip x (j+1)) j u.otherB.code := by
    rw [u.select.1]
    exact change h 1
  have t := alternating u u.otherB rfl rfl n
  obtain ⟨p,q⟩ := each h n
  obtain ⟨p',q'⟩ := each g n
  dsimp only
  rw [p,q,p',q',t.2.2]
  have r : (u.q ^^ u.otherB.q)=(!direct u.a) := by
    simp [otherB]
  rw [r]
  exact ⟨t.2.1,rfl⟩

theorem direct_write (h : Strip x j u.code) (d : direct u.a=true) :
    let y := Switch.flip x (j+1)
    frame y 27 j=frame x 27 j ∧ frame y 91 j=(!frame x 91 j) := by
  have a := (feedback h 0).2
  have b := (feedback h 1).2
  rw [d] at a b
  exact ⟨(show ∀ p q : Bool, (p ^^ q)=false → q=p by decide) _ _ a,
    (show ∀ p q : Bool, (p ^^ q)=true → q=(!p) by decide) _ _ b⟩

/-- A change on ray 2 alone switches the initial register from zero
to eight. The two signed parities agree before their writes and differ
after them. -/
theorem zero_switch (q : Bool) (h : Strip x j (Port.mk 0 false q).code) :
    let y := Switch.flip x (j+2)
    y (j+1)=x (j+1) ∧ frame y 27 j=frame x 27 j ∧
    frame y 64 (j+1)=(!frame x 64 (j+1)) ∧ frame y 91 j=(!frame x 91 j) := by
  have g : Strip (Switch.flip x (j+2)) j (Port.mk 8 false q).code := by
    rw [(high q).1]
    exact change h 2
  obtain ⟨a,b⟩ := current h
  obtain ⟨c,d⟩ := current g
  obtain ⟨e,f⟩ := current (run_step h)
  obtain ⟨k,l⟩ := current (run_step g)
  rw [← add] at f l
  exact ⟨c.trans a.symm,d.trans b.symm,
    k.trans ((high q).2.1.trans (congrArg Bool.not e.symm)),
    l.trans ((high q).2.2.trans (congrArg Bool.not f.symm))⟩

end Port
end Rule30.Double
