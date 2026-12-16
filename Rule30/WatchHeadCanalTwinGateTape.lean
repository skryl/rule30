import Rule30.WatchHeadCanalTwinGateRead

/-! The exact tape at every command through the first empty tape,
or at every command forever on the two continuing inputs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate
open Meter.Thirteen
open Two (Data)
open Flare.Focus.Path (state plus)
set_option Elab.async false
variable {x : Row} {p : Data} {a : Bool} {k : Nat}

theorem repeatTape (a : Bool) (e : 8≤k) :
    Split.current (a,false) k=Cycle.current (false,false) k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [Split.current,Cycle.current,state,state,plus,plus]
  cases a <;> rfl

theorem Start.infinite (h : Start x (a,false)) (e : 8≤k) :
    view (run x (time k)) k=(Split.current (a,false) k).tape := by
  let j := (k-8)/3
  obtain ⟨f,g,s,_⟩ := Cycle.clock j
  obtain ⟨l,m,n⟩ := Cycle.cycle (p:=(false,false)) (by decide) j
  rw [repeatTape _ e,view,time,if_neg (by omega : ¬k<8),if_neg (by omega : ¬k<8)]
  have u : k=Cycle.turn j ∨ k=Cycle.turn j+1 ∨ k=Cycle.turn j+2 := by
    unfold Cycle.turn j;omega
  rcases u with v|v|v
  · rw [v,l,f,show (Cycle.turn j-8)%3=0 by unfold Cycle.turn;omega]
    exact lockedHead (h.continues (by unfold Cycle.date;omega)) (by unfold Cycle.date;omega)
  · rw [v,m,g,show (Cycle.turn j+1-8)%3=1 by unfold Cycle.turn;omega]
    exact lockedMiddle (h.continues (by unfold Cycle.date;omega)) (by unfold Cycle.date;omega)
  rw [v,n,s,show (Cycle.turn j+2-8)%3=2 by unfold Cycle.turn;omega]
  exact lockedLast (h.continues (by unfold Cycle.date;omega)) (by unfold Cycle.date;omega)

theorem Start.tape (h : Start x p) : Aligned (run x) p := by
  intro k l
  by_cases z : k<count p
  · exact h.finite z
  rcases p with ⟨a,b⟩
  cases b
  · exact h.infinite (by simp [count] at z;omega)
  simp [Split.Covers,count] at l z
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate
