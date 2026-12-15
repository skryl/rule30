import Rule30.CompassBellApertureSevenSpark
import Rule30.WatchHeadCanalFit
namespace Rule30.Watched.Control.Seven.Edge.Fuse
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

open Harbor (detector)

def base := run Spark.quietRow 4
def due (n : Nat) := 15*n+11

theorem startTime (n : Nat) : run base (due n)=run Spark.quietRow (15*(n+1)) := by
  rw [base,←run_add,show 4+due n=15*(n+1) by unfold due;omega]

def target (n : Nat) (b : Bool) := Spring.replace b (run base (due n)) 0
def preload (n : Nat) (b : Bool) := Latch.fit base (due n) 0 (target n b)

theorem fit (n : Nat) (b : Bool) :
    run (preload n b) (due n)=target n b ∧
      ∀ j≤due n,∀ i : Int,i> -↑(due n)+↑j → run (preload n b) j i=run base j i := by
  obtain ⟨h,f⟩ := Latch.fitted base (due n) 0 (target n b)
  refine ⟨h.trans ?_,by simpa only [Int.zero_sub] using f⟩
  funext i
  change (if i≤0 then target n b i else _)=_
  split
  · rfl
  cases b <;> simp [target,Spring.replace,flip,show i≠0 by omega]

theorem original (n : Nat) : preload n false=base := by
  have e := fit n false
  apply Classical.byContradiction
  intro h
  apply run_ne_of_bounded h (r:= -↑(due n)) _ (due n) e.1
  intro i u
  exact e.2 0 (by omega) _ (by omega)

theorem beyond (n : Nat) : Rightmost (preload n true) base (-↑(due n)) := by
  obtain ⟨h,f⟩ := fit n true
  have p (j : Nat) (u : j≤due n) (i : Int) (l : -↑(due n)+↑j<i) :
      run (preload n true) j i=run base j i := f _ u _ l
  refine ⟨?_,fun i u => p 0 (by omega) i (by omega)⟩
  intro v
  have a (j : Nat) (u : j≤due n) :
      run (preload n true) j (-↑(due n)+↑j)=run base j (-↑(due n)+↑j) := by
    induction j with
    | zero => simpa [run] using v
    | succ j ih =>
      rw [run,run,step,step,show -↑(due n)+(↑(j+1:Nat):Int)-1= -↑(due n)+↑j by omega,
        ih (by omega),p j (by omega) _ (by omega),p j (by omega) _ (by omega)]
  have l := a _ (Nat.le_refl _)
  rw [h,show -(↑(due n):Int)+↑(due n)=0 by omega,target,Spring.replace,if_pos rfl,
    flip,if_pos rfl] at l
  exact (Bool.not_eq_self _).mp l

theorem before (n : Nat) (b : Bool) {j : Nat} (h : j<due n) :
    ¬detector.fires (run (preload n b) j) := by
  intro g
  have p := (fit n b).2 j (by omega)
  by_cases l : j+2<due n
  · apply Spark.silent (4+j)
    rw [run_add,←base]
    intro k
    rw [←p _ (by have l0 : k.val<6 := k.isLt;change -2+(↑k.val:Int)>_;omega)]
    exact g k
  have q := (Harbor.word _).mp g
  obtain ⟨x,z⟩ := Spark.phase (4+j)
  rw [run_add,←base] at z
  have f := q.2.2.2.1
  rw [p _ (by omega),z] at f
  unfold due at h l
  change Harbor.rail ((3+(4+j))%15) 142=false at f
  rcases (show (3+(4+j))%15=1 ∨ (3+(4+j))%15=2 by omega) with e|e <;>
    rw [e] at f <;> revert f <;> decide +kernel

theorem fires (n : Nat) (b : Bool) (j : Nat) :
    detector.fires (run (preload n b) j) ↔ b=true ∧ ∃ k,j=due n+17+30*k := by
  by_cases u : j<due n
  · exact iff_of_false (before n b u) (by rintro ⟨_,k,p⟩;omega)
  have t := Spark.switch (n+1) (j-due n) b
  rw [←startTime n] at t
  change detector.fires (run (target n b) (j-due n)) ↔ _ at t
  rw [←(fit n b).1,←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt u)] at t
  rw [t]
  exact and_congr Iff.rfl (exists_congr (fun _ => by omega))

end Rule30.Watched.Control.Seven.Edge.Fuse
