import Rule30.QuickIslandsRingControl

/-! The effect of a one-cell edit persists through the handoff
and arbitrarily many subsequent readouts. -/
namespace Rule30.Quick.Islands.Ring

def enabled : Script → Nat → Prop
  | [], t => signal t
  | o::p, t => if t<240 then o.second=true ∧ t=77 else enabled p (t-240)

theorem complement (p : Script) (v : Bool) (t : Nat) :
    event p (!v) t ↔ enabled p t ∧ ¬event p v t := by
  induction p generalizing v t with
  | nil =>
    cases v <;> simp [event,enabled]
  | cons a p ih =>
    rw [event,event,enabled]
    split
    · rw [alternate]
      cases h : a.report v <;> simp
    rw [opposite,ih]

variable {o : Op} {p q : Script} {v : Bool} {x : Row}

theorem edit (h : armed (o::p) v x) (m : o.second=false) :
    let y := flip (run x 60)
    Silent y 180 ∧ armed p (!(o.next v)) (run y 180) := by
  unfold armed at h
  rw [west,Op.west,phase,together] at h
  have a := (Islands.write _ h).2
  rw [m,test,if_neg (by decide),together,together] at a
  obtain ⟨s,b⟩ := edited_idle a
  obtain ⟨c,d⟩ := still b
  obtain ⟨e,f⟩ := still d
  rw [←run_add,←run_add] at f
  rw [Op.next,m,Bool.xor_false]
  exact ⟨s.add (c.add e),f⟩

theorem reverse (h : armed (p++o::q) v x) (m : o.second=false) :
    let t := 240*p.length+60
    let y := flip (run x t)
    Silent y 180 ∧
      ∀ k,watch.fires (run y (180+k)) ↔
        enabled q k ∧ ¬watch.fires (run x (t+180+k)) := by
  have g := carry h
  obtain ⟨s,b⟩ := edit g m
  dsimp only
  rw [run_add]
  refine ⟨s,?_⟩
  intro k
  rw [run_add,exact b,complement,show 240*p.length+60+180=240*p.length+240 by omega,
    run_add x,run_add x,exact (execute g).1]

end Rule30.Quick.Islands.Ring
