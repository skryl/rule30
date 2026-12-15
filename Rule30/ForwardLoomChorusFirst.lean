import Rule30.ForwardLoomChorusWave

/-! The first alarm needs only the suffix 0100. Every shorter word
already occurs in the quiet cycle. The longer five-sample test is
the one proved to work on arbitrary restarts. -/
namespace Rule30.ForwardLoom.Chorus
open Rotor.Front.Pair.Compass.Queue.Flare

def four (x : Row) (t : Nat) :=
  3≤t ∧ sample x (t-3)=false ∧ sample x (t-2)=true ∧
    sample x (t-1)=false ∧ sample x t=false

def initial (x : Row) (t : Nat) := four x t ∧ ∀u<t, ¬four x u

variable {x : Row} {t b n : Nat}

theorem absent (a : ∀ j<t+1, sample x j=pulse (position n j)) :
    ¬four x t := by
  have table : ∀ p : Phase, pulse p=false → pulse (advance p 1)=true →
      pulse (advance p 2)=false → pulse (advance p 3)=false → False := by
    decide +kernel
  rintro ⟨l,c,d,e,f⟩
  rw [a _ (by omega)] at c d e f
  refine table (position n (t-3)) c ?_ ?_ ?_
  · rw [←position_add,show t-3+1=t-2 by omega,d]
  · rw [←position_add,show t-3+2=t-1 by omega,e]
  · rw [←position_add,show t-3+3=t by omega,f]

theorem matchFour (h : Armed x (site n)) (e : first x (b+1)) : initial x b := by
  obtain ⟨i,q,c,l⟩ := timing h e
  have u : (7*n+b)%11=6 := congrArg Fin.val q
  have z (j : Nat) (a : 1≤j) (d : j≤3) :
      position n (b-j)=⟨6-j,by omega⟩ := by
    apply Fin.ext
    dsimp only [position]
    omega
  refine ⟨⟨by omega,?_,?_,?_,c⟩,fun t r => absent (n:=n) (fun j g => i j (by omega))⟩
  all_goals
    rw [i _ (by omega),z _ (by omega) (by omega)]
    simp only [pulse]
    decide

theorem firstFive (h : Armed x (site n)) :
    earliestReport x t ↔ Column.Heartbeat.breaks x t := by
  rw [Column.Heartbeat.first_miss h]
  refine ⟨?_,onset h⟩
  intro e
  have r : rings x := Classical.byContradiction
    (fun f => holds (n:=n) (fun i _ => steady h f i) e.1)
  obtain ⟨k,z⟩ := earliest (h.detector.mp r)
  have a := h.report z
  rw [show 11*k+flightTime n=11*k+flightTime n-1+1 by unfold flightTime;omega] at a
  obtain ⟨g,m⟩ := onset h a
  rcases Nat.lt_trichotomy t (11*k+flightTime n-1) with v|v|v
  · exact False.elim (m _ v e.1)
  · rwa [v]
  exact False.elim (e.2 _ v g)

theorem firstFour (h : Armed x (site n)) :
    initial x t ↔ Column.Heartbeat.breaks x t := by
  rw [Column.Heartbeat.first_miss h]
  refine ⟨?_,matchFour h⟩
  intro e
  have r : rings x := Classical.byContradiction
    (fun f => absent (n:=n) (fun i _ => steady h f i) e.1)
  obtain ⟨k,z⟩ := earliest (h.detector.mp r)
  have a := h.report z
  rw [show 11*k+flightTime n=11*k+flightTime n-1+1 by unfold flightTime;omega] at a
  obtain ⟨g,m⟩ := matchFour h a
  rcases Nat.lt_trichotomy t (11*k+flightTime n-1) with v|v|v
  · exact False.elim (m _ v e.1)
  · rwa [v]
  exact False.elim (e.2 _ v g)

theorem everyThree (h : Armed x (site n)) (r : ¬rings x) (s : Nat) (a b c : Bool) :
    ∃ u : Fin 11, sample x (s+u.val)=a ∧ sample x (s+u.val+1)=b ∧ sample x (s+u.val+2)=c := by
  have table : ∀ p : Phase, ¬∀ u : Fin 11, ¬
      (pulse (advance p u.val)=a ∧ pulse (advance (advance p u.val) 1)=b ∧
      pulse (advance (advance p u.val) 2)=c) := by
    cases a <;> cases b <;> cases c <;> decide +kernel
  apply Classical.byContradiction
  intro e
  apply table (position n s)
  intro u w
  refine e ⟨u,?_⟩
  simp only [steady h r,position_add]
  exact w

end Rule30.ForwardLoom.Chorus
