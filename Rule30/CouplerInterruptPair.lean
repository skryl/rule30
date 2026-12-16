import Rule30.CouplerInterruptCancel

/-! Literal neighboring inputs. Equal bits send early or late.
The natural order passes future decisions through unchanged.
The reverse order suppresses the station and all western copies. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Interrupt

def command (x : Row) (d : Int) (a b : Bool) : Row :=
  fun i => if i=d+105 then a else if i=d+106 then b else x i

def clocked (v : Bool) : Nat := if v then 323 else 336

variable {x : Row} {d : Int}

theorem Two.passCommand (h : Two x d) : command x d false true=x := by
  funext i
  by_cases a : i=d+105 <;> by_cases b : i=d+106 <;>
    simp [command,a,b,h.low,h.high]

theorem Two.cancelCommand (h : Two x d) :
    Off (command x d true false) d ∧
    Locked (run (command x d true false) 385) (d+41) 371 := by
  have u : command x d true false=reversed x d := by
    funext i
    by_cases a : i=d+105 <;> by_cases b : i=d+106 <;>
      simp [command,reversed,change,a,b,h.low,h.high]
  rw [u]
  exact h.cancel

theorem Two.equalCommand (h : Two x d) (a : Bool) (j : Nat) :
    First (command x d a a) (d-41*↑j) (clocked a+129*j) ∧
    Pulse (run (command x d a a) (clocked a+129*j)) (d-41*↑j) := by
  cases a with
  | false =>
    have u : command x d false false=cleared x d := by
      funext i
      by_cases a : i=d+105 <;> by_cases b : i=d+106 <;>
        simp [command,cleared,a,b,h.low,h.high]
    rw [u]
    exact h.send j
  | true =>
    have u : command x d true true=raised x d := by
      funext i
      by_cases a : i=d+105 <;> by_cases b : i=d+106 <;>
        simp [command,raised,a,b,h.low,h.high]
    rw [u]
    exact h.report j

theorem Two.decision (h : Two x d) (a b : Bool) (j : Nat) :
    (∃ t, hit (run (command x d a b) t) (d-41*↑j)) ↔
    a=b ∨ (a=false ∧ b=true ∧ ∃ t, hit (run x t) (d-41*↑j)) := by
  by_cases e : a=b
  · subst b
    exact iff_of_true ⟨_,(h.equalCommand a j).1.1⟩ (.inl rfl)
  rcases show (a=false ∧ b=true) ∨ (a=true ∧ b=false) by
    cases a <;> cases b <;> simp_all with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [h.passCommand]
  exact iff_of_false (fun ⟨t,r⟩ => h.cancelCommand.1 j t r) (by simp)

theorem Two.equality (h : Two x d) (g : Off x d) (a b : Bool) (j : Nat) :
    (∃ t, hit (run (command x d a b) t) (d-41*↑j)) ↔ a=b := by
  rw [h.decision]
  exact ⟨fun q => q.elim id fun ⟨_,_,t,r⟩ => False.elim (g j t r), Or.inl⟩

theorem equality (a b : Bool) :
    (∃ t, hit (run (command (reference true) 0 a b) t) 0) ↔ a=b := by
  obtain ⟨h,g,_⟩ := both true
  simpa only [Int.natCast_zero,Int.mul_zero,Int.sub_zero] using h.equality g a b 0

end Interrupt
end Rule30.Coupler
