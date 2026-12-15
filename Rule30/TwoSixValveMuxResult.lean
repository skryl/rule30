import Rule30.TwoSixValveMuxBudget
import Rule30.TwoSixValveMuxWalk

/-!
The new raw-row observer gives precisely the previous outputs.
It remains an external, growing controller with nonlocal probes.
-/
namespace Rule30.Two.Six.Valve.Mux
open Ray.Field (Board)
open Ray (Table)
open Rail (key arity program source)
open Loader (incoming complete encoder)

def test (s : Board) (w : List Bool) (m n : Nat) :=
  ∃ u, Run s w (program w m) (source w m) (n+1) u ∧ Scout.Output s u true

def observe (x : Row) (n : Nat) :=
  ∃ k, complete (incoming x k)=true ∧
    test ⟨x,16+k⟩ (incoming x k) (arity (incoming x k)) n

def alarm (x : Row) := ∃ n, observe x n

variable {m : Nat}

theorem loader_eq (p : Table m) (c : Ray.State m) (n : Nat) :
    observe (encoder.row (Log.input p c)) n ↔ Loader.observe (encoder.row (Log.input p c)) n := by
  let w := key p (Finite.initial c)
  have h := Log.valid.initial c
  have e (k : Nat) : incoming (encoder.row w) k=Loader.sampled (Loader.seed w) k := by
    rw [Loader.physical];rfl
  have y : key p (Finite.initial c)<+:w := List.prefix_rfl
  have t : test (Loader.seed w) w (arity w) n ↔
      ∃ u, Run (Loader.seed w) w p (Finite.initial c) (n+1) u ∧ Scout.Output (Loader.seed w) u true := by
    rw [Rail.number y h,test,Rail.recover y h,Rail.original y h]
  have l : (⟨encoder.row w,16+w.length⟩ : Board)=Loader.seed w := by rw [Loader.physical];rfl
  change observe (encoder.row w) n ↔ Loader.observe (encoder.row (key p (Finite.initial c))) n
  rw [Loader.select h p]
  have a := Loader.calibrated (Log.input p c)
  constructor
  · rintro ⟨k,g,x⟩
    rw [e] at g
    have v : k=w.length := (Loader.sharp h p k).mp g
    rw [v,e,Loader.whole,l] at x
    obtain ⟨_,r,b⟩ := t.mp x
    obtain ⟨_,f,d⟩ := Run.back (P:=p) (c:=c) a r
    exact ⟨_,(Loader.same _).mpr f,(d.report _).mpr b⟩
  rintro ⟨_,r,b⟩
  obtain ⟨_,f,d⟩ := Run.forward (P:=p) (c:=c) a ((Loader.same _).mp r)
  refine ⟨w.length,?_,?_⟩
  · rw [e];exact (Loader.sharp h p w.length).mpr rfl
  rw [e,Loader.whole,l]
  exact t.mpr ⟨_,f,(d.report _).mp b⟩

theorem correct (p : Table m) (c : Ray.State m) (n : Nat) :
    observe (encoder.row (Log.input p c)) n ↔ Two.stopped p (iterateSource (Two.step p) c (n+1)) := by
  rw [loader_eq,Loader.correct]

theorem equivalent (p : Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔ alarm (encoder.row (Log.input p c)) := by
  rw [Loader.equivalent,Loader.alarm,alarm]
  exact exists_congr fun n => (loader_eq p c n).symm

end Rule30.Two.Six.Valve.Mux
