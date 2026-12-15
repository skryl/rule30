import Rule30.WatchHeadCanalEdgePast

/-! Move a reference phase to any prescribed tick. An earlier
observer sees either the right zero tail or the certified history. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def prepare (s t : Nat) := rewind (run source s) (15+↑s) t
def base (s t : Nat) : Int := -41*↑(12*s+t+5:Nat)
def root (s t : Nat) : Int := 12+↑s-↑t

variable (s t : Nat)

theorem limit (i : Int) (l : 15+↑s<i) : run source s i=false := by
  induction s generalizing i with
  | zero => exact short _ (by omega)
  | succ s ih =>
    rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem complete : run (prepare s t) t=run source s := (restored (limit s) t).1

theorem right (i : Int) (e : 15+↑s-↑t<i) : prepare s t i=false :=
  (restored (limit s) t).2 0 (by omega) i (by omega)

theorem finite : Finite (prepare s t) := ⟨_,right s t⟩

theorem silent (h : Fin 13) (u : Nat) : ¬Seen (run (prepare s t) u) (-↑(distance h)) := by
  by_cases a : t≤u
  · rw [show u=t+(u-t) by omega,run_add,complete,←run_add]
    exact (word h _).1
  by_cases g : t≤96+s+u
  · have q : run (prepare s t) u=run past (96+s+u-t) := by
      apply unique (t:=t-u) ((finite s t).run _) ((show Finite past from ⟨_,empty⟩).run _)
      rw [←run_add,←run_add,show u+(t-u)=t by omega,
        show 96+s+u-t+(t-u)=96+s by omega,run_add,back,complete]
    rw [q]
    exact history h _
  intro e
  have p := e ⟨3,by decide⟩
  have q := range h
  have f := (restored (limit s) t).2 u (by omega) (-↑(distance h)+↑(3:Nat)) (by omega)
  exact Bool.false_ne_true (f.symm.trans p)

private theorem lead (k : Nat) : Lower (run source s) (-41*↑k) (8+s+k) := by
  induction k with
  | zero => simpa using block s
  | succ k ih => rw [show -41*↑(k+1:Nat)=-41*↑k-41 by omega];exact ih.west

theorem left : Lower (prepare s t) (base s t) 0 := by
  have a := (lead s (12*s)).phase (u:=8) (by omega)
  rw [←complete s t] at a
  have e := (Latch.west a).west.west.west.west.west
  rw [show base s t= -41*↑(12*s:Nat)-41*↑t-41-41-41-41-41 by unfold base;omega]
  exact e.phase (by decide)

theorem upperSource : Fast.Top source 12 11 := sourceTop.higher 11

def crown (u : Nat) := if u%2=0 then 11 else 12

theorem cycling (u : Nat) : Ray.walk 11 u=crown u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [Ray.walk,ih,crown,crown]
    split <;> split <;> first | omega | decide

theorem crest (p : t%2=0) : Fast.Top (prepare s t) (root s t) (crown s) := by
  apply recoverTop (t:=t) (finite _ _)
  have g : Ray.walk (crown s) t=crown s := by
    have q (k : Nat) : Ray.walk (crown s) (2*k)=crown s := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.mul_succ,Ray.walk,Ray.walk,ih,crown]
        split <;> decide
    exact (show t=2*(t/2) by omega).symm ▸ q (t/2)
  intro i
  rw [frame,complete,g,←cycling]
  have f := upperSource.run s i
  rw [frame] at f
  rw [show root s t+↑i+↑t=12+↑i+↑s by unfold root;omega]
  exact f

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge
