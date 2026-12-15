import Rule30.TwoSixValveTrackBoot

/-!
The single-tap window triggers, delayed launches and direct
operand reads define one execution. Every completed instruction
has its own physical alarm sample.
-/
namespace Rule30.Two.Six.Valve.Track
open Ray (Table)
open Ray.Field (Board Calibrated)
open Log (Entry)
open Rail (arity program source)
open Loader (incoming complete encoder)

variable {m : Nat}

inductive Run (s : Board) (w : List Bool) (p : Table m) (a : Entry m) :
    Nat → Machine m → Prop where
  | initial {u : Machine m} : Prime s w a u → Run s w p a 0 u
  | more {n : Nat} {u v : Machine m} :
      Run s w p a n u → Dispatch s p u v → Run s w p a (n+1) v

def test (s : Board) (w : List Bool) (m n : Nat) :=
  ∃ u, Run s w (program w m) (source w m) (n+1) u ∧ Output s u true

def observe (x : Row) (n : Nat) :=
  ∃ k, complete (incoming x k)=true ∧
    test ⟨x,16+k⟩ (incoming x k) (arity (incoming x k)) n

def alarm (x : Row) := ∃ n, observe x n

variable {s : Board} {p : Table m} {c : Ray.State m} {a : Entry m} {w : List Bool}
variable {n : Nat} {u v : Machine m}

theorem Run.unique (x : Run s w p a n u) (y : Run s w p a n v) : u=v := by
  induction x generalizing v with
  | initial e => cases y with | initial t => exact e.unique t
  | more _ e ih =>
    cases y with
    | more t g =>
      rw [←ih t] at g
      exact e.unique g

abbrev Reach (s : Board) (p : Table m) (c : Ray.State m) :=
  Run s (Log.input p c) p (Finite.initial c)

theorem represented (h : Calibrated s) (r : Head s) (a : Reach s p c n u) :
    Encodes s u (Pipe.active p c n) := by
  induction n generalizing u with
  | zero =>
    cases a with
    | initial e => exact e.initial h
  | succ n ih =>
    cases a with
    | more x g =>
      obtain ⟨v,y,t,_⟩ := (ih x).step r p
      rw [g.unique y,Pipe.active,Log.next_step]
      exact t

theorem runs (h : Calibrated s) (r : Head s) (p : Table m) (c : Ray.State m) (n : Nat) :
    ∃ u, Reach s p c n u := by
  induction n with
  | zero =>
    obtain ⟨_,g⟩ := prime h (Log.input p c) (Finite.initial c)
    exact ⟨_,.initial g⟩
  | succ _ ih =>
    obtain ⟨u,x⟩ := ih
    obtain ⟨v,e,_⟩ := (represented h r x).step r p
    exact ⟨v,.more x e⟩

theorem reported (h : Calibrated s) (r : Head s) (a : Reach s p c (n+1) u) :
    Output s u true ↔ Two.stopped p (iterateSource (Two.step p) c (n+1)) := by
  cases a with
  | more x e =>
    obtain ⟨v,g,_,y⟩ := (represented h r x).step r p
    rw [e.unique g]
    rw [Pipe.active,←Log.next_step (Finite.step p),(Finite.record p c (n+1)).1] at y
    rw [Two.stopped,←Grid.bit_iff]
    exact ⟨fun t => y.unique t,fun l => by rw [l] at y;exact y⟩

theorem recover (p : Table m) (c : Ray.State m) (n : Nat) :
    observe (encoder.row (Log.input p c)) n ↔
    ∃ u, Reach (Loader.seed (Log.input p c)) p c (n+1) u ∧
      Output (Loader.seed (Log.input p c)) u true := by
  let w := Rail.key p (Finite.initial c)
  have h := Log.valid.initial c
  have e (k : Nat) : incoming (encoder.row w) k=Loader.sampled (Loader.seed w) k := by
    rw [Loader.physical];rfl
  have y : Rail.key p (Finite.initial c)<+:w := List.prefix_rfl
  have t : test (Loader.seed w) w (arity w) n ↔
      ∃ u, Run (Loader.seed w) w p (Finite.initial c) (n+1) u ∧ Output (Loader.seed w) u true := by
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
    observe (encoder.row (Log.input p c)) n ↔ Two.stopped p (iterateSource (Two.step p) c (n+1)) := by
  rw [recover]
  have h := Loader.calibrated (Log.input p c)
  have r := Loader.headed (Log.input p c)
  constructor
  · rintro ⟨_,x,y⟩
    exact (reported h r x).mp y
  intro g
  obtain ⟨u,t⟩ := runs h r p c (n+1)
  exact ⟨u,t,(reported h r t).mpr g⟩

theorem equivalent (p : Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔ alarm (encoder.row (Log.input p c)) := by
  constructor
  · rintro ⟨n,h⟩
    have v := Two.fixed h 1
    rw [iterateSource,iterateSource] at v
    exact ⟨n,(correct p c n).mpr (by rw [Log.next_step,v];exact h)⟩
  rintro ⟨n,h⟩
  exact ⟨n+1,(correct p c n).mp h⟩

end Rule30.Two.Six.Valve.Track
