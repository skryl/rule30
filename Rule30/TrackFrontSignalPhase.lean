import Rule30.TrackFrontSignalBar

namespace Rule30.TrackFront.Signal
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
open Coupler.Wicket (Ready Low FirstLow before hold mask)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 700000

/-! Check all starting phases, including words spanning two visits. -/

variable {x : Row} {a : Int} {k t : Nat}

theorem phases (h : Ready x a) (u : Open x a k) (d : t<11*k+6) :
    (t<11*k+4 → ¬code x a t) ∧ ¬shortCode x a t := by
  let j := t/11
  let r := t%11
  have e : t=11*j+r := by unfold j r;omega
  have g := live h (k:=j) (fun i l => u i (by unfold j at *;omega))
  have l : r<11 := by unfold r;omega
  rw [e]
  by_cases late : r<4
  · rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega) with z|z|z|z <;>
      simp [z,code,shortCode,Nat.add_assoc,g.three,g.four,g.five,g.seven]
  by_cases y : r<6
  · constructor
    · intro m
      have p : pin x a (11*j+11)=true := by
        rw [←Nat.mul_succ]
        exact (live h (k:=j+1) (fun i f => u i (by omega))).high
      have s := (g.quiet p).1
      rcases (show r=4 ∨ r=5 by omega) with z|z <;>
        simp [z,code,Nat.add_assoc,g.five,g.seven,s]
    rcases (show r=4 ∨ r=5 by omega) with z|z <;>
      simp [z,shortCode,Nat.add_assoc,g.five,g.seven]
  have p : pin x a (11*j+11)=true := by
    rw [←Nat.mul_succ]
    exact (live h (k:=j+1) (fun i f => u i (by omega))).high
  obtain ⟨s,v⟩ := g.quiet p
  rcases (show r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 by omega) with z|z|z|z|z <;>
    simp [z,code,shortCode,Nat.add_assoc,g.seven,s,p] <;>
    cases m : pin x a (11*j+9) <;> simp_all only [Bool.false_eq_true,Bool.true_eq_false,
      Bool.not_eq_true,Bool.not_eq_false,not_true_eq_false,not_false_eq_true,implies_true,
      true_implies,false_implies,and_false,false_and,and_true,true_and]

theorem early (h : Ready x a) (g : FirstLow x a (k+1)) :
    code x a (11*k+4) ∧ (∀t,t<11*k+4 → ¬code x a t) ∧
    shortCode x a (11*k+6) ∧ (∀t,t<11*k+6 → ¬shortCode x a t) := by
  have u : Open x a k := fun j l => g.2 j (by omega)
  have w := live h u
  have v := g.1
  rw [Low,Nat.mul_succ] at v
  obtain ⟨f,m,n,p⟩ := w.alarm v
  refine ⟨?_,fun _ l => (phases h u (by omega)).1 l,?_,fun _ l => (phases h u l).2⟩
  · exact ⟨w.four,w.five,f,w.seven,m,n⟩
  exact ⟨f,w.seven,m,n,p⟩

end Rule30.TrackFront.Signal
