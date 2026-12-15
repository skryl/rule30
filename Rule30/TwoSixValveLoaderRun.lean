import Rule30.TwoSixValveLoaderParse

/-!
A single entry point takes only a Rule 30 row. The key, arity,
program, initial label and digit length come from its stationary
input stream. Execution uses the simultaneous online scout.
-/
namespace Rule30.Two.Six.Valve.Loader
open Ray (Table State)
open Ray.Field (Board)
open Log (Entry)
open Rail (arity key program source)

variable {m : Nat}

def boot (s : Board) (w : List Bool) (a : Entry m) (u : Pipe.Unit m) :=
  ∃ z, Scout.Found s w.length z ∧
    ∃ n, Scout.sync s z w n=true ∧ (∀ j<n, Scout.sync s z w j=false) ∧
      u=⟨Scout.fire s z (w.length-3) (z.now+n),a.1,a.1.val+1,a.2.length⟩

inductive Run (s : Board) (w : List Bool) (p : Table m) (a : Entry m) :
    Nat → Pipe.Unit m → Prop where
  | initial {u : Pipe.Unit m} : boot s w a u → Run s w p a 0 u
  | more {n : Nat} {u v : Pipe.Unit m} :
      Run s w p a n u → Scout.Dispatch s p u v → Run s w p a (n+1) v

def test (s : Board) (w : List Bool) (m n : Nat) :=
  ∃ u, Run s w (program w m) (source w m) (n+1) u ∧ Scout.Output s u true

def incoming (x : Row) (k : Nat) := sampled ⟨x,0⟩ k

def observe (x : Row) (n : Nat) :=
  ∃ k, complete (incoming x k)=true ∧
    test ⟨x,16+k⟩ (incoming x k) (arity (incoming x k)) n

def alarm (x : Row) := ∃ n, observe x n

variable {s : Board} {w : List Bool} {p : Table m} {c : Ray.State m} {a : Entry m} {u : Pipe.Unit m}

theorem on_time (g : boot s w a u) : w.length≤u.port.now := by
  obtain ⟨z,h,n,_,_,rfl⟩ := g
  have f := available h
  simp only [Scout.fire]
  omega

theorem boot_eq :
    boot s (Log.input p c) (Finite.initial c) u ↔ Scout.Prime s p c u := by
  have g := (Finite.record p c 0).2.2.2
  change (Finite.initial c).2.length=c.x+c.y+1 at g
  simp only [boot,g,Scout.Prime]
  rfl

theorem same (n : Nat) : Run s (Log.input p c) p (Finite.initial c) n u ↔ Scout.Reach s p c n u := by
  constructor
  · intro h
    induction h with
    | initial g => exact .initial (boot_eq.mp g)
    | more _ g ih => exact .more ih g
  intro h
  induction h with
  | initial g => exact .initial (boot_eq.mpr g)
  | more _ g ih => exact .more ih g

theorem select (h : Log.valid a) (p : Table m) (n : Nat) :
    observe (encoder.row (key p a)) n ↔
      ∃ u, Run (seed (key p a)) (key p a) p a (n+1) u ∧
        Scout.Output (seed (key p a)) u true := by
  let w := key p a
  have e (k : Nat) : incoming (encoder.row w) k=sampled (seed w) k := by rw [physical];rfl
  have y : key p a<+:w := List.prefix_rfl
  have t : test (seed w) w (arity w) n ↔
      ∃ u, Run (seed w) w p a (n+1) u ∧ Scout.Output (seed w) u true := by
    rw [Rail.number y h,test,Rail.recover y h,Rail.original y h]
  have l : (⟨encoder.row w,16+w.length⟩ : Board)=seed w := by rw [physical];rfl
  change observe (encoder.row w) n ↔ _
  constructor
  · rintro ⟨k,g,x⟩
    rw [e] at g
    have v : k=w.length := (sharp h p k).mp g
    rw [v,e,whole,l] at x
    exact t.mp x
  intro g
  refine ⟨w.length,?_,?_⟩
  · rw [e];exact (sharp h p w.length).mpr rfl
  rw [e,whole,l]
  exact t.mpr g

theorem correct (p : Table m) (c : Ray.State m) (n : Nat) :
    observe (encoder.row (Log.input p c)) n ↔ Two.stopped p (iterateSource (Two.step p) c (n+1)) := by
  have e := select (Log.valid.initial c) p n
  change observe (encoder.row (key p (Finite.initial c))) n ↔ _
  rw [e]
  have h := calibrated (Log.input p c)
  have r := headed (Log.input p c)
  constructor
  · rintro ⟨u,x,y⟩
    exact (Scout.Reach.report h r ((same _).mp x)).mp y
  intro g
  obtain ⟨u,t⟩ := Scout.runs h r p c (n+1)
  exact ⟨u,(same _).mpr t,(Scout.Reach.report h r t).mpr g⟩

theorem equivalent (p : Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔ alarm (encoder.row (Log.input p c)) := by
  constructor
  · rintro ⟨n,h⟩
    have v := Two.fixed h 1
    rw [iterateSource,iterateSource] at v
    exact ⟨n,(correct p c n).mpr (by rw [Log.next_step,v];exact h)⟩
  rintro ⟨n,h⟩
  exact ⟨n+1,(correct p c n).mp h⟩

end Rule30.Two.Six.Valve.Loader
