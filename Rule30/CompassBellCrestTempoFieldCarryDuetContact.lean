import Rule30.CompassBellCrestTempoFieldCarryDuetAlarm

/-! The returned selector carries the parity of all previous inequalities. Until
the first disagreement the two physical taps read the two literal inputs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Echo (Pattern)


def history (u v : Menu) (i : Nat) := Recur.state (wire u v) false (6*i)
def clean (u v : Menu) (i : Nat) := ∀j<i,u j=v j
def start (u v : Menu) (i : Nat) := clean u v i ∧ u i≠v i

variable {u v : Menu} {i j k t : Nat}

theorem guard (u v : Menu) (i : Nat) :
    Recur.state (wire u v) false (6*i+4)=history u v i := by
  have p := formed u v i
  rw [Recur.state,Recur.state,Recur.state,Recur.state,p.1,p.2.1,p.2.2.1,p.2.2.2,history]
  cases Recur.state (wire u v) false (6*i) <;> rfl

theorem selector (u v : Menu) (i : Nat) :
    Recur.state (wire u v) false (index i)=(!(history u v i^^u i)) := by
  rw [index,Recur.state,guard,left]
  rfl

theorem update (u v : Menu) (i : Nat) :
    history u v (i+1)=(history u v i^^u i^^v i) := by
  rw [history,show 6*(i+1)=index i+1 by unfold index;omega,
    Recur.state,selector,right]
  cases history u v i <;> cases u i <;> cases v i <;> rfl

theorem returned (h : clean u v i) : history u v i=false := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [update,ih (fun j l => h _ (by omega)),h i (by omega)]
    cases v i <;> rfl

theorem tied (h : clean u v i) :
    Recur.state (wire u v) false (index i)=(!u i) := by
  simp [selector,returned h]

theorem heads (h : clean u v i) :
    let x := install u v
    let a := run x (period*index i+8614)
    let b := run x (Choral.second x (index i))
    Contacts a (-8614) (!u i) (v i) ∧ a (-8577)=u i ∧
      b (-8581+↑(delay (!u i)))=v i ∧ b (-8586)=(!u i) ∧ b (-8585)=(!v i) ∧
        Choral.raw x (index i)=(!u i&&v i) := by
  have g := (Choral.activated (wire u v) false).1.facts (index i)
  dsimp only at g
  rwa [(Choral.activated _ _).2,tied h,right,Bool.not_not] at g

theorem first (u v : Menu) (t : Nat) :
    (alarm (run (install u v)) t ∧ ∀s<t,¬alarm (run (install u v)) s) ↔
      ∃i,t=stamp i ∧ start u v i := by
  simp only [stream]
  constructor
  · rintro ⟨⟨i,rfl,d⟩,f⟩
    refine ⟨i,rfl,?_,d⟩
    intro j l
    exact Classical.byContradiction (fun q =>
      f (stamp j) (by unfold stamp index pulse period;omega) ⟨j,rfl,q⟩)
  rintro ⟨i,rfl,g,q⟩
  refine ⟨⟨i,rfl,q⟩,?_⟩
  rintro _ l ⟨j,rfl,d⟩
  exact d (g _ (by unfold stamp index pulse period at l;omega))

theorem controller (h : start u v i) :
    let x := install u v
    Recur.gate x (index i+1) 0=true ∧
      Choral.second x (index i+1)=period*(index i+1)+8615 ∧
      Choral.raw x (index i+1)=true := by
  obtain ⟨g,z⟩ := Choral.activated (wire u v) false
  have p : Recur.state (wire u v) false (index i+1)=true := by
    rw [show index i+1=6*(i+1) by unfold index;omega]
    change history u v (i+1)=true
    rw [update,returned h.1]
    have d := h.2
    cases a : u i <;> cases b : v i <;> simp [a,b] at d ⊢
  have a := (g.facts (index i+1)).2.2.2.2.2
  rw [z,p,show index i+1=6*(i+1) by unfold index;omega,(formed _ _ _).1] at a
  dsimp only [install]
  rw [Choral.second,(g.live _).2,z,p]
  exact ⟨rfl,rfl,a⟩

theorem latency (h : clean u v i) :
    stamp i=Choral.second (install u v) (index i)+(if u i then 611 else 613) := by
  obtain ⟨g,z⟩ := Choral.activated (wire u v) false
  rw [stamp,pulse,Choral.second,install,(g.live _).2,z,tied h]
  cases u i <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet
