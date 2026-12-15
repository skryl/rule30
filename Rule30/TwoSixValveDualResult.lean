import Rule30.TwoSixValveDualRun

/-!
The dual-predicate observer receives just the row. Its stationary
input decoder recovers the table and initial coded word. Each new
control block contains the physical alarm for its own transition.
-/
namespace Rule30.Two.Six.Valve.Dual
open Ray (Table)
open Ray.Field (Board)
open Rail (arity program source)
open Loader (incoming complete encoder)
open Track (Output)
variable {m : Nat}

def test (s : Board) (w : List Bool) (m n : Nat) :=
  ∃ u, Run s w (program w m) (source w m) (n+1) u ∧ Output s u true

def observe (x : Row) (n : Nat) :=
  ∃ k, complete (incoming x k)=true ∧
    test ⟨x,16+k⟩ (incoming x k) (arity (incoming x k)) n

def alarm (x : Row) := ∃ n, observe x n

theorem recover (p : Table m) (c : Ray.State m) (n : Nat) :
    observe (encoder.row (input p c)) n ↔
    ∃ u, Reach (Loader.seed (input p c)) p c (n+1) u ∧
      Output (Loader.seed (input p c)) u true := by
  let w := Rail.key p (coded (Finite.initial c))
  have h := coded_valid (Log.valid.initial c)
  have e (k : Nat) : incoming (encoder.row w) k=Loader.sampled (Loader.seed w) k := by
    rw [Loader.physical];rfl
  have y : Rail.key p (coded (Finite.initial c))<+:w := List.prefix_rfl
  have t : test (Loader.seed w) w (arity w) n ↔
      ∃ u, Run (Loader.seed w) w p (coded (Finite.initial c)) (n+1) u ∧ Output (Loader.seed w) u true := by
    rw [Rail.number y h,test,Rail.recover y h,Rail.original y h]
  have l : (⟨encoder.row w,16+w.length⟩ : Board)=Loader.seed w := by rw [Loader.physical];rfl
  change observe (encoder.row w) n ↔ _
  constructor
  · rintro ⟨k,g,x⟩
    rw [e] at g
    have v : k=w.length := (Loader.sharp h p k).mp g
    rw [v,e,Loader.whole,l] at x
    exact t.mp x
  intro f
  refine ⟨w.length,?_,?_⟩
  · rw [e];exact (Loader.sharp h p w.length).mpr rfl
  rw [e,Loader.whole,l]
  exact t.mpr f

theorem correct (p : Table m) (c : Ray.State m) (n : Nat) :
    observe (encoder.row (input p c)) n ↔ Two.stopped p (iterateSource (Two.step p) c (n+1)) := by
  rw [recover]
  have h := Loader.calibrated (input p c)
  have r := Loader.headed (input p c)
  constructor
  · rintro ⟨_,x,y⟩
    exact (reported h r x).mp y
  intro g
  obtain ⟨u,t⟩ := runs h r p c (n+1)
  exact ⟨u,t,(reported h r t).mpr g⟩

theorem equivalent (p : Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔ alarm (encoder.row (input p c)) := by
  constructor
  · rintro ⟨n,h⟩
    have v := Two.fixed h 1
    rw [iterateSource,iterateSource] at v
    exact ⟨n,(correct p c n).mpr (by rw [Log.next_step,v];exact h)⟩
  rintro ⟨n,h⟩
  exact ⟨n+1,(correct p c n).mp h⟩

end Rule30.Two.Six.Valve.Dual
