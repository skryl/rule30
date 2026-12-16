import Rule30.PentaInputDrive

/-! A fixed receiving cell with a 442-tick opportunity, and an
eastbound cell with a 170-tick opportunity. No bound on the number
of attempts occurs in either physical board. -/
namespace Rule30.Penta.Slant.Difference.Input
set_option Elab.async false

def stationary : Plan where
  period := 442
  index := fun _ => 16
  gap := by decide
  right := by intros;omega
  lock := by intro k;unfold Aligned anchor;omega

def moving : Plan where
  period := 170
  index := fun k => 16+17*(k+1)
  gap := by decide
  right := by intros;omega
  lock := by intro k;unfold Aligned anchor;omega

theorem fixedSite (k : Nat) :
    stationary.site k=179 ∧ stationary.tick k=442*(k+1) ∧
    stationary.stop k=442*(k+1)+1224 := by
  simp only [stationary,Plan.stop,Plan.site,Plan.tick,date,port,anchor]
  simp only [and_true,true_and]
  omega

theorem ray (k : Nat) :
    moving.site k=179+↑(moving.tick k) ∧ moving.tick k=170*(k+1) ∧
    moving.stop k=1224+1326*(k+1) := by
  simp only [moving,Plan.stop,Plan.site,Plan.tick,date,port,anchor]
  simp only [and_true,true_and]
  omega

theorem least {a : Bits} (h : ∃ k,a k=true) : ∃k, firstHigh a k := by
  obtain ⟨k,e⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases z : ∃ n<k,a n=true
    · obtain ⟨n,b,u⟩ := z
      exact ih n b u
    exact ⟨k,e,fun n l => by cases d : a n;rfl;exact False.elim (z ⟨n,l,d⟩)⟩

theorem Plan.exact (p : Plan) (a : Bits) :
    alarm (p.drive a) ↔ ∃ k,a k=true := by
  constructor
  · intro w
    apply Classical.byContradiction
    intro h
    apply normal _ w
    intro t
    rw [p.unchanged (fun k _ => by cases e : a k;rfl;exact False.elim (h ⟨k,e⟩))]
    rfl
  intro h
  obtain ⟨k,g⟩ := least h
  exact (p.armed g).alarm

theorem Plan.rhythm (p : Plan) (a : Bits) :
    (∀t,p.drive a t (-7)=beat t) ↔ ¬∃ k,a k=true := by
  constructor
  · intro h
    exact mt (p.exact a).mpr (normal h)
  intro h t
  rw [p.unchanged (fun k _ => by cases e : a k;rfl;exact False.elim (h ⟨k,e⟩))]
  rfl

theorem Plan.time (p : Plan) (a : Bits) (d : Nat) :
    firstEnd (p.drive a) d ↔ ∃k,firstHigh a k ∧ d=p.stop k := by
  constructor
  · intro h
    obtain ⟨k,b⟩ := least ((p.exact a).mp ⟨_,h.2.1⟩)
    have e : firstEnd (p.drive a) (p.stop k) := (p.armed b).first
    have l := h.2.2 _ e.2.1
    have g := e.2.2 _ h.2.1
    exact ⟨k,b,by unfold firstEnd at h e;omega⟩
  rintro ⟨k,b,rfl⟩
  exact (p.armed b).first

end Rule30.Penta.Slant.Difference.Input
