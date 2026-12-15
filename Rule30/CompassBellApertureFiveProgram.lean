import Rule30.CompassBellApertureFiveSigned

/-!
The same input restriction and stationary exit for arbitrary instruction
lists. Test selected operations directly, with no formula expansion.
-/
namespace Rule30.Watched.Control.Motion.Quint.Space

open Store
open Pulse.Five (issue execute)

variable {α : Type}

def contact (n : Nat) := 21*elapsed n+90

def plant (as : Pulse.Five.Program α) (v : α → Bool) (i : State := 0) :=
  full (install as v) (symbol i) []

theorem raw (as : Pulse.Five.Program α) (i : State) (j : Int) :
    Signed (fun v => plant as v i j) := by
  let n := travel as.length+distance (elapsed as.length)
  let p := rail (elapsed as.length) (train [] probe)
  have e (v : α → Bool) :
      plant as v i j=build (compile (install as v) p) (symbol i) (j-↑n) := by
    rw [plant,full,load,start,←FeedRail.shifts,FeedRail.shift,(shape as v).1,(shape as v).2]
  by_cases h : j-↑n≤0
  · refine (controller as p (-(j-↑n)).toNat).equal ?_
    intro v
    rw [e,build,if_pos h]
  exact .inl ⟨(symbol i).testBit (j-↑n-1).toNat, fun v => by dsimp;rw [e,build,if_neg h]⟩

theorem program (as : Pulse.Five.Program α) (v : α → Bool) (i : State) :
    let q := answerBit (execute v as i)
    run (plant as v i) (contact as.length) 2=q ∧
    if q then First (plant as v i) (contact as.length+1)
    else ¬alarm.eventually (plant as v i) := by
  obtain ⟨a,b⟩ := run_ok (initial_word i) (as.map (issue v))
  have g : Has (result (install as v) (symbol i)) (execute v as i) := b
  obtain ⟨p,h⟩ := deliver (m:=install as v) a g.tag probe
  have d : Twelve.Guard.deadline (time (install as v))=contact as.length := by
    rw [(shape _ _).2]
    unfold contact elapsed Twelve.Guard.deadline Twelve.Guard.countFor
    omega
  rw [d] at h
  dsimp only
  refine ⟨?_,?_⟩
  · rw [plant,full,show train [] probe=probe from rfl,h.eq]
    exact stored _ p
  cases e : answerBit (execute v as i) <;> rw [e] at p
  · exact mt h.eventual.mp (Control.skip p.value)
  exact h.completes (n:=1) (Control.take p.value)

def pair : Pulse.Five.Program Bool := [.test false,.test true]

theorem two (v : Bool → Bool) :
    run (plant pair v 0) 1995930 2=(v false && !v true) ∧
    if v false && !v true then First (plant pair v 0) 1995931
    else ¬alarm.eventually (plant pair v 0) := by
  have p : answerBit (execute v pair 0)=(v false && !v true) := by
    change answerBit (Pulse.Five.act (some (v false)) (Pulse.Five.act (some (v true)) 0))=_
    cases v false <;> cases v true <;> decide +kernel
  have t := program pair v 0
  rw [p] at t
  exact t

end Rule30.Watched.Control.Motion.Quint.Space
