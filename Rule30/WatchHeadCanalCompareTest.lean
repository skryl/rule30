import Rule30.WatchHeadCanalCompareTable

/-! Both branches are local. An intervened row is a separate
experiment and does not supply control to the ordinary orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare

def look (o : Op) (b : Int) := b+↑(probe o).2

theorem contact {o : Op} {s : Case} {x : Row} {b : Int}
    (h : Agree (lay b 0 (fuel o s)) x (b+533)) :
    trace x b 0 (probe o).1 ∧
    run x (probe o).1 (look o b)=pin o s ∧
    Outcome (run x (probe o).1) b (truth o s) (duration o s false) ∧
    Outcome (flip (run x (probe o).1) (look o b)) b (!truth o s) (duration o s true) := by
  obtain ⟨u,f,uf,hf⟩ := bounds o s false
  obtain ⟨v,g,_,_⟩ := bounds o s true
  obtain ⟨p,z,e,w⟩ := inspected (checked o s) b
  simp only [verify,Bool.and_eq_true,beq_iff_eq,Nat.zero_add] at e
  have q := h.after (probe o).1
  rw [w,Nat.zero_add] at q
  have r : look o b=b+1+↑((probe o).2-1) := by unfold look;omega
  refine ⟨h.quiet p (by omega),?_,certified e.1.2 q (by unfold duration;omega),?_⟩
  · rw [←q _ (by unfold look;omega),r,upper]
    exact e.1.1
  have j := q.edit (look o b)
  rw [r,complement] at j
  rw [r]
  exact certified e.2 j (by unfold duration;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare
