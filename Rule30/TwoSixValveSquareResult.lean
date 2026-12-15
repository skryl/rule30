import Rule30.TwoSixValveSquareRun

/-!
Only the finite initial key changes. The ordinary dual observer
recovers the doubled table from the stationary startup sequence.
-/
namespace Rule30.Two.Six.Valve.Square
open Ray (Table)
open Ray.Field (Board)
open Rail (arity program source)
open Loader (incoming complete encoder)
open Track (Output)
open Dual (coded coded_valid Run test)
variable {m : Nat}

theorem recover (p : Table m) (c : Ray.State m) (n : Nat) :
    Dual.observe (encoder.row (key p c)) n ↔
    ∃ u, Reach (Loader.seed (key p c)) p c (n+1) u ∧
      Output (Loader.seed (key p c)) u true := by
  let w := Rail.key p (coded (start c))
  have h := coded_valid (valid c)
  have e (k : Nat) : incoming (encoder.row w) k=Loader.sampled (Loader.seed w) k := by
    rw [Loader.physical];rfl
  have y : Rail.key p (coded (start c))<+:w := List.prefix_rfl
  have t : test (Loader.seed w) w (arity w) n ↔
      ∃ u, Run (Loader.seed w) w p (coded (start c)) (n+1) u ∧ Output (Loader.seed w) u true := by
    rw [Rail.number y h,test,Rail.recover y h,Rail.original y h]
  have l : (⟨encoder.row w,16+w.length⟩ : Board)=Loader.seed w := by rw [Loader.physical];rfl
  change Dual.observe (encoder.row w) n ↔ _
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
    Dual.observe (encoder.row (key p c)) n ↔ Two.stopped p (iterateSource (Two.step p) c (n+1)) := by
  rw [recover]
  have h := Loader.calibrated (key p c)
  have r := Loader.headed (key p c)
  constructor
  · rintro ⟨_,x,y⟩
    exact (reported h r x).mp y
  intro g
  obtain ⟨u,t⟩ := runs h r p c (n+1)
  exact ⟨u,t,(reported h r t).mpr g⟩

theorem accepts (p : Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔ Dual.alarm (encoder.row (key p c)) := by
  constructor
  · rintro ⟨n,h⟩
    have v := Two.fixed h 1
    rw [iterateSource,iterateSource] at v
    exact ⟨n,(correct p c n).mpr (by rw [Log.next_step,v];exact h)⟩
  rintro ⟨n,h⟩
  exact ⟨n+1,(correct p c n).mp h⟩

def input (p : Table m) (c : Ray.State m) := key (table p) (config c)

theorem even (p : Table m) (c : Ray.State m) (n : Nat) :
    Dual.observe (encoder.row (input p c)) (2*n+1) ↔
      Two.stopped p (iterateSource (Two.step p) c (n+1)) := by
  rw [input,correct,show 2*n+1+1=2*(n+1) by omega,checkpoint,stopped]

theorem equivalent (p : Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔ Dual.alarm (encoder.row (input p c)) := by
  rw [input,halts,accepts]

end Rule30.Two.Six.Valve.Square
