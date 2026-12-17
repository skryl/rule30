import Rule30.LampSteerRun

/-!
Every three-input truth table gives a fixed initial layout. The changing
word itself chooses the number of passes. The two probes are independent
diagnostic runs starting at tick 319 and are never part of the compiler.
-/
namespace Rule30.LampSteer
open Quick.Seven.Library.Steer.Motor
open Quick.Seven.Library.Steer.Motor.Signal
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 30000000

variable (g : Op) (a : Input) (high : Nat)

theorem late :
    rounds g a high = 36 ↔ more (memory g a high) = true := by
  rw [rounds,count,more]
  cases (memory g a high).testBit 1 <;> cases (memory g a high).testBit 6 <;> decide

theorem probe79 :
    heard (flip (stage g a high) 79) ↔ stage g a high 79 = true := by
  have h := (path g a high).2.2
  rw [checks,Bool.and_eq_true,Bool.and_eq_true] at h
  rw [(flags g a high).1,(ready g a high).whole,
    show (79:Int) = 48+30+↑(1:Nat) by decide,flip_seed]
  exact exactReach (prepared _ _) (by decide) h.1.2

theorem probe84 :
    heard (flip (stage g a high) 84) ↔ rounds g a high = 36 := by
  have h := (path g a high).2.2
  rw [checks,Bool.and_eq_true] at h
  rw [late,(ready g a high).whole,show (84:Int) = 48+30+↑(6:Nat) by decide,flip_seed]
  exact exactReach (prepared _ _) (by decide) h.2

/-- At least one of the two physical branch cells is decisive on every run. -/
theorem causal :
    ∃ j : Int, (j=79 ∨ j=84) ∧
      (heard (flip (stage g a high) j) ↔ ¬ heard (board g a high)) := by
  by_cases l : rounds g a high = 36
  · cases e : answer g a
    · exact ⟨84,.inr rfl,by rw [probe84,accepts,e];simp [l]⟩
    have low : stage g a high 79 = false := by
      rw [branch] at l
      cases h : stage g a high 79 <;> simp_all
    exact ⟨79,.inl rfl,by rw [probe79,accepts,e,low];decide⟩
  exact ⟨79,.inl rfl,by rw [probe79,accepts,early g a high l];simp⟩

local instance (p : Input → Prop) [DecidablePred p] : Decidable (∃ i, p i) :=
  decidable_of_iff (¬∀ i, ¬p i) (by
    constructor
    · intro h
      exact Classical.byContradiction (fun no => h (fun i e => no ⟨i,e⟩))
    rintro ⟨i,e⟩ f
    exact f i e)

private theorem varies : ∀ u : Op, ∀ b : Bool,
    ∃ i : Input, (routes u).testBit i.val=b := by decide +kernel

private theorem sameAnswer : ∀ u : Op, ∀ b : Bool,
    (∃ i j : Input, i ≠ j ∧ answer u i=b ∧ answer u j=b) →
    ∀ q : Bool, ∃ i : Input, answer u i=b ∧ (routes u).testBit i.val=q := by
  decide +kernel

/-- Every program takes both the short and the long path on actual inputs. -/
theorem differentLengths :
    (∃ i, rounds g i high < 36) ∧ (∃ j, rounds g j high = 36) := by
  obtain ⟨i,p⟩ := varies g false
  obtain ⟨j,q⟩ := varies g true
  refine ⟨⟨i,?_⟩,j,(late _ _ _).mpr ((path _ _ _).2.1.trans q)⟩
  have n : rounds g i high ≠ 36 := by rw [Ne,late,(path _ _ _).2.1,p];decide
  rw [branch] at n ⊢
  split <;> first | decide | split <;> simp_all

/-- If two inputs give the same answer, that answer occurs on both paths. -/
theorem sameResult (b : Bool) (h : ∃ i j : Input, i ≠ j ∧ answer g i=b ∧ answer g j=b) :
    (∃ i, answer g i=b ∧ rounds g i high ≠ 36) ∧
    (∃ j, answer g j=b ∧ rounds g j high = 36) := by
  obtain ⟨i,u,p⟩ := sameAnswer g b h false
  obtain ⟨j,v,q⟩ := sameAnswer g b h true
  exact ⟨⟨i,u,by rw [Ne,late,(path _ _ _).2.1,p];decide⟩,
    j,v,(late _ _ _).mpr ((path _ _ _).2.1.trans q)⟩

/-- Pack a Boolean function once, independently of the raw three-bit input. -/
def compile (f : Input → Bool) : Op :=
  ⟨pack (fun i => if h : i<8 then f ⟨i,h⟩ else false) 8,pack_lt _ 8⟩

theorem computes (f : Input → Bool) :
    heard (board (compile f) a high) ↔ f a = true := by
  rw [accepts]
  simp [answer,compile,pack_bit,a.isLt]

end Rule30.LampSteer
