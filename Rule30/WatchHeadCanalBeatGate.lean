import Rule30.WatchHeadCanalBeatRead

/-! Site 2 remains an active input to the next alarm on all
live phase-15 visits, even after the western handoff. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
open Watched.Control (Rail pairs shove push)
open Compare (Clear)
variable {x : Row} {n t : Nat}

theorem past (p : Origin x n) (e : Clear x t) (l : t≤n) :
    Origin (run x t) (n-t) := by
  induction t with
  | zero => exact p
  | succ t ih =>
    have a := ih (fun i h => e _ (by omega)) (by omega)
    rw [show n-t=n-(t+1)+1 by omega] at a
    apply a.restart
    cases r : run x t 1 with
    | false => rfl
    | true =>
      exact (e t (by omega) ((atZero _).mpr ⟨a.low,r⟩)).elim

theorem clocked (p : Origin x n) (e : Clear x t) (q : n%36=21)
    (a : t%36=14 ∨ t%36=15) : run x t 0=false := by
  by_cases h : t<n
  · have g := past p e (by omega)
    rw [show n-t=n-(t+1)+1 by omega] at g
    exact g.low
  have g := past (t:=n) p (fun i l => e i (by omega)) (Nat.le_refl _)
  rw [Nat.sub_self] at g
  have v := port (k:=t-n) g (by omega)
  rwa [←run_add,Nat.add_sub_of_le (by omega)] at v

theorem opening (p : Origin x n) (e : Clear x t) (q : n%36=21) (a : t%36=15) :
    run x (t-1) 0=false ∧ run x (t-1) 1=false ∧ run x t 0=false := by
  have h := clocked (t:=t-1) p (fun i l => e i (by omega)) q (by omega)
  refine ⟨h,?_,clocked p e q (Or.inr a)⟩
  cases r : run x (t-1) 1 with
  | false => rfl
  | true => exact (e _ (show t-1<t by omega) ((atZero _).mpr ⟨h,r⟩)).elim

theorem transfer (p : Origin x n) (e : Clear x t) (q : n%36=21) (a : t%36=15) :
    run x t 1=run x (t-1) 2 := by
  obtain ⟨i,j,_⟩ := opening p e q a
  have m : run x t=Rule30.step (run x (t-1)) := by
    rw [←run,show (t-1).succ=t by omega]
  rw [m,Rule30.step,show (1:Int)-1=0 by decide,
    show (1:Int)+1=2 by decide,i,j]
  simp [localRule]

theorem controls (p : Origin x n) (e : Clear x t) (q : n%36=21) (a : t%36=15)
    (v : Bool) :
    Watched.alarm.fires (Rule30.step (trial (run x (t-1)) 2 v)) ↔ v=true := by
  obtain ⟨i,j,w⟩ := opening p e q a
  have m : run x t=Rule30.step (run x (t-1)) := by
    rw [←run,show (t-1).succ=t by omega]
  rw [m,Rule30.step] at w
  rw [atZero,hit,Rule30.step,Rule30.step]
  simp [trial,show (1:Int)-1=0 by decide,show (1:Int)+1=2 by decide,
    i,j,localRule] at w ⊢
  exact fun _ => w

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
