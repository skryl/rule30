import Rule30.CompassBellCrestTempoFieldCarryDuetContact
import Rule30.CompassBellCrestTempoFieldCarryPingOnset

/-! The first differing digit also produces the first physical joint high.
Its orientation selects the current second head or the following one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Echo (Pattern)


def turnAt (u : Menu) (i : Nat) := index i + if u i then 1 else 0

variable {u v : Menu} {i j k t : Nat}

theorem direct (u v : Menu) (k : Nat) :
    Choral.raw (install u v) k=(Recur.state (wire u v) false k && wire u v k) := by
  have g := ((Choral.activated (wire u v) false).1.facts k).2.2.2.2.2
  rwa [(Choral.activated _ _).2] at g

theorem block (h : clean u v i) (a : 6*i≤k) (b : k<index i) :
    Choral.raw (install u v) k=false := by
  have p := formed u v i
  have q : Recur.state (wire u v) false (6*i)=false := returned h
  rw [direct]
  rcases show k=6*i ∨ k=6*i+1 ∨ k=6*i+2 ∨ k=6*i+3 ∨ k=6*i+4 by
    unfold index at b;omega with e|e|e|e|e
  · rw [e,q,Bool.false_and]
  · rw [e,p.2.1,Bool.and_false]
  · rw [e,p.2.2.1,Bool.and_false]
  · rw [e,Recur.state,Recur.state,Recur.state,p.1,p.2.1,p.2.2.1,q]
    rfl
  rw [e,guard,returned h,Bool.false_and]

theorem early (h : clean u v i) (l : k<index i) :
    Choral.raw (install u v) k=false := by
  let j := k/6
  have a : j≤i ∧ 6*j≤k ∧ k≤index j := by unfold j index at *;omega
  have e : clean u v j := fun r q => h r (by omega)
  by_cases q : k=index j
  · rw [q,direct,tied e,right,h j (by unfold index at *;omega)]
    cases v j <;> rfl
  exact block e a.2.1 (by omega)

theorem firstJoint (h : start u v i) :
    Choral.raw (install u v) (turnAt u i)=true ∧
      ∀k<turnAt u i,Choral.raw (install u v) k=false := by
  constructor
  · have d := h.2
    rw [turnAt]
    cases a : u i
    · rw [if_neg (by decide),Nat.add_zero,direct,tied h.1,right,a]
      cases b : v i <;> simp [a,b] at d ⊢
    exact (controller h).2.2
  intro k l
  by_cases a : k<index i
  · exact early h.1 a
  unfold turnAt at l
  split at l
  · rename_i p
    rw [show k=index i by omega,direct,tied h.1,p]
    rfl
  omega

theorem silent (h : u=v) (k : Nat) : Choral.raw (install u v) k=false := by
  subst v
  exact early (i:=k) (fun _ _ => rfl) (by unfold index;omega)

theorem least (h : u≠v) : ∃i,start u v i := by
  have q : ∃i,u i≠v i := by
    apply Classical.byContradiction
    exact fun g => h (funext fun i => Classical.byContradiction fun d => g ⟨i,d⟩)
  obtain ⟨j,d⟩ := q
  have aux (k : Nat) (s : ∃j≤k,u j≠v j) : ∃i,start u v i := by
    induction k with
    | zero =>
      obtain ⟨i,b,r⟩ := s
      exact ⟨i,fun _ _ => by omega,r⟩
    | succ k ih =>
      by_cases p : clean u v (k+1)
      · obtain ⟨i,b,r⟩ := s
        exact ⟨i,fun j l => p _ (by omega),r⟩
      apply ih
      apply Classical.byContradiction
      exact fun q => p fun i l => Classical.byContradiction fun d => q ⟨i,by omega,d⟩
  exact aux j ⟨_,Nat.le_refl _,d⟩

theorem rawIff (u v : Menu) :
    (∃k,Choral.raw (install u v) k=true) ↔ u≠v := by
  constructor
  · rintro ⟨k,g⟩ h
    rw [silent h] at g
    contradiction
  intro h
  obtain ⟨i,d⟩ := least h
  exact ⟨_,(firstJoint d).1⟩

theorem ping (u v : Menu) (t : Nat) :
    Ping.test (run (install u v)) 1 t ↔
      ∃k,t=pulse k ∧ Choral.raw (install u v) k=true ∧
        ¬Choral.raw (install u v) (k-1)=true ∧ 2≤k := by
  obtain ⟨a,b⟩ := Choral.activated (wire u v) false
  simp only [direct]
  rw [install,Ping.start a b,Echo.starts (Echo.installed _ _)]
  rfl

theorem firstPing (h : start u v i) :
    let r := run (install u v)
    let t := pulse (turnAt u i)
    Ping.test r 1 t ∧ ∀s<t,¬Ping.test r 1 s := by
  obtain ⟨a,b⟩ := firstJoint h
  have l : 2≤turnAt u i := by unfold turnAt index;omega
  dsimp only
  simp only [ping]
  refine ⟨⟨_,rfl,a,by rw [b _ (by omega)];decide,l⟩,?_⟩
  rintro _ e ⟨k,rfl,g,_⟩
  rw [b _ (by unfold pulse period at e;omega)] at g
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet
