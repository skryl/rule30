import Rule30.CompassBellApertureSevenSoundPortRivetFreeRun

/-! Single-site diagnostics at the actual contact. A quiet result
can be activated independently at either tested site. Each active
branch has a one-site veto five steps before the lost beat. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Free

def trial (x : Row) (i : Int) := run (Sentry.flip x i) 5

variable {x : Row} {i : Int}

theorem Face.fixed (h : Face x) (l : 0<i) : Has (Sentry.flip x i) (-9) 10 471 := by
  intro k u
  rw [Sentry.flip,Tower.trial,if_neg (by omega)]
  exact h.left k u

theorem Face.same (h : Face x) (l : 0<i) :
    (∀t<5, Healthy (run (Sentry.flip x i) t) (20+t)) ∧
      Frame (trial x i) 25 := by
  have a := h.fixed l
  refine ⟨?_,late a (show 5≤5 by decide)⟩
  intro t u
  exact ⟨late a (by omega),fun e=>by rw [pending a u] at e;cases e⟩

theorem Face.changed (h : Face x) (l : 0<i) :
    alarm (trial x i)=(!answer (Sentry.flip x i)) := by
  rw [(h.same l).2.read,trial,(respond (h.fixed l)).1]

theorem Face.intervene (h : Face x) :
    alarm (trial x 1)=(!x 1) ∧ alarm (trial x 3)=(x 1 || x 3) := by
  rw [h.changed (by decide),h.changed (by decide)]
  have m := h.shield
  simp [answer,test,Sentry.flip,Tower.trial,←h.equal]
  cases g : x 1 <;> simp [g] at m ⊢
  simp [m]

theorem Face.enable (h : Face x) (q : ask x=false) :
    alarm (trial x 1)=true ∧ alarm (trial x 3)=true := by
  simp [ask,check] at q
  simp [h.intervene,q.1,q.2]

theorem Face.veto (h : Face x) (q : ask x=true) :
    ∃i : Int,(i=1 ∨ i=3) ∧ alarm (trial x i)=false := by
  by_cases m : x 1=true
  · exact ⟨1,Or.inl rfl,by simp [h.intervene,m]⟩
  simp [ask,check,m] at q
  exact ⟨3,Or.inr rfl,by simp [h.intervene,m,q]⟩

theorem intervention (h : Entry x) (v : Open x j) :
    (launch x j=false → alarm (trial (input x j) 1)=true ∧
      alarm (trial (input x j) 3)=true) ∧
    (launch x j=true → ∃i : Int,(i=1 ∨ i=3) ∧ alarm (trial (input x j) i)=false) :=
  ⟨(sampleAt h v).1.enable,(sampleAt h v).1.veto⟩

end Free

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
