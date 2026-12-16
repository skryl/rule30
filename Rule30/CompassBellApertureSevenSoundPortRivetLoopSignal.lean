import Rule30.CompassBellApertureSevenSoundPortRivetLoopHigh
import Rule30.CompassBellApertureSevenSoundPortRivetLoopEdit

/-! The fixed clock has arbitrarily late one-site perturbations.
The intrinsic alarm and the missing oscillator pulse agree on
every finite mask and the corresponding generated tag runs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Loop
open Bell.Crest.Scan

def quiet (x : Row) (t : Nat) :=
  marker x=decide (t%13=12) ∧ sound x=decide (t%13=12) ∧
    miss x=false ∧ ¬alarm.fires x

structure Break (x : Row) (t : Nat) : Prop where
  earlier : ∀u<t,quiet (run x u) u
  due : t%13=12
  present : marker (run x t)=true
  lost : sound (run x t)=false
  low : miss (run x t)=true
  hit : alarm.fires (run x t)

variable {x y : Row} {j : Nat} {q : Requests} {w : List Bool} {k : Nat}

theorem breaking (s : Stage y high) (a : Rightmost x y (pin j)) :
    Break x (date j) := by
  obtain ⟨m,r,t,u,v⟩ := delivery s a
  have d : date j%13=12 := by unfold date;omega
  exact ⟨fun t l=>⟨m _ (by omega),r t l⟩,d,
    (m _ (Nat.le_refl _)).trans (decide_eq_true d),t,u,v⟩

theorem quietForever (s : Stage y high) (t : Nat) : quiet (run y t) t :=
  have e : Same y y (pin t) := fun _ _=>rfl
  ⟨pulses s e (by unfold date;omega),priorPulse s e (by unfold date;omega)⟩

theorem firstMiss (q : Requests) (t : Nat) : Break (load q) t ↔ ∃i,Start q i ∧ t=date i := by
  constructor
  · intro f
    obtain ⟨j,u⟩ := choose ((exact q).mp ⟨_,f.hit⟩)
    have b : ¬date j<t := fun h=>(f.earlier _ h).2.2.2 (first u).hit
    have e : ¬t<date j := fun h=>(first u).first.2 _ h f.hit
    exact ⟨j,u,by omega⟩
  rintro ⟨j,u,rfl⟩
  exact breaking admitted (launches u)

theorem eventual (q : Requests) :
    (∃t,miss (run (load q) t)=true) ↔ alarm.eventually (load q) := by
  rw [exact]
  constructor
  · rintro ⟨t,g⟩
    apply Classical.byContradiction
    intro a
    rw [idle (q:=q) (fun i=>Bool.eq_false_iff.mpr (fun u=>a ⟨i,u⟩)),
      (quietForever admitted t).2.2.1] at g
    contradiction
  intro h
  obtain ⟨i,a⟩ := choose h
  exact ⟨_,(breaking admitted (launches a)).low⟩

theorem generated (h : Domain w k) (t : Nat) :
    Break (tape w) t ↔ ∃i,Rise.FirstPass w i ∧ t=date i := by
  rw [installed,firstMiss]
  simp only [start h]

theorem real (h : Domain w k) :
    (∃t,miss (run (tape w) t)=true) ↔
      Halts CTS.next CTS.halted (Drain.initial Rise.target (Rise.seed w)) := by
  rw [←drain h,installed,eventual]

theorem varying (n : Nat) :
    let j := n+1
    let hot := tape (pair (j+1) j)
    let cold := tape (pair (j+1) (j+1))
    cold=base ∧ (∀t,quiet (run cold t) t) ∧
    (∀i,i≠pin j → hot i=cold i) ∧ pin j< -↑n ∧ hot (pin j)= !cold (pin j) ∧
    n<date j ∧ Break hot (date j) ∧
    (∀i<j,Pins (run hot (26*i+24)) true true) ∧ Rise.FirstPass (pair (j+1) j) j := by
  dsimp only
  rw [fixed,activeAt]
  exact ⟨rfl,quietForever admitted,(single _).2,by unfold pin date;omega,(single _).1,
    by unfold date;omega,breaking admitted (near _),(late _).2.1,firstPass _⟩

end Loop

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
