import Rule30.Countdown

/-!
Place a fresh program to the left of a clock at a specified beat.
The inverse only uses the known phase schedule, and hence the same
initial word works on both outcomes of the zero test.
-/
namespace Rule30.Preload
open Packet Channel Countdown CountRail

abbrev Bits := Nat → Bool

/-- Read the n sites immediately left of a, nearest first. -/
def Before (x : Row) (a : Int) (n : Nat) (v : Bits) :=
  ∀ i : Nat, i < n → x (a-1-i) = v i

/-- Undo one Rule 30 update in the frame moving right. The two bits
nearest the strip on its right are supplied in the low bits of g. -/
def restore (g : Nat) (v : Bits) : Nat → Bool
  | 0 => g.testBit 1
  | 1 => g.testBit 0
  | i+2 => v i ^^ (restore g v (i+1) || restore g v i)

def pre (g : Nat) (v : Bits) : Bits := fun i => restore g v (i+2)

variable {x : Row} {a : Int} {g n t : Nat} {v : Bits}

theorem Before.next (h : Before x a n (pre g v)) (b : Has x a 2 g) :
    Before (step x) (a+1) n v := by
  have r (i : Nat) (hi : i < n+2) : x (a+1-i) = restore g v i := by
    match i with
    | 0 => simpa [restore] using (b 1 (by decide)).symm
    | 1 => simpa [restore] using (b 0 (by decide)).symm
    | i+2 =>
      rw [show a+1-↑(i+2) = a-1-↑i by omega]
      exact h i (by omega)
  intro i hi
  rw [step, localRule,show a+1-1-↑i-1 = a+1-↑(i+2) by omega,
    show a+1-1-↑i+1 = a+1-↑i by omega,show a+1-1-↑i = a+1-↑(i+1) by omega,
    r (i+2) (by omega),r (i+1) (by omega),r i (by omega),restore]
  simp

def rewind (g : Nat) : Nat → Bits → Bits
  | 0, v => v
  | t+1, v => rewind g t (pre (evolve g t) v)

theorem Before.beat (h : Before x a n (rewind g t v)) (b : Has x a 27 g)
    (le : t ≤ 12) : Before (run x t) (a+t) n v := by
  induction t generalizing v with
  | zero => simpa [rewind,run] using h
  | succ t ih =>
    rw [rewind] at h
    rw [run,show a+↑(t+1) = a+↑t+1 by omega]
    exact (ih h (by omega)).next (b.after t (by omega))

def plan : Nat → Bits → Bits
  | 0, v => v
  | k+1, v => plan k (rewind (phase k) 12 v)

def Scheduled (x : Row) (a : Int) (k : Nat) :=
  ∀ i < k, Has (run x (12*i)) (edge a i) 27 (phase i)

theorem Before.execute (h : Before x a n (plan t v)) (b : Scheduled x a t) :
    Before (run x (12*t)) (edge a t) n v := by
  induction t generalizing v with
  | zero => simpa [edge,plan,run] using h
  | succ k ih =>
    rw [plan] at h
    have p := ih h (fun i hi => b i (by omega))
    rw [show edge a (k+1) = edge a k+↑(12:Nat) by unfold edge; omega,Nat.mul_succ,run_add]
    exact p.beat (b k (by omega)) (by decide)

theorem Before.tape (u : List Token) (h : Before x a (span u+24) (back u)) :
    Tape x a u := by
  rw [← List.append_nil u]
  apply Tape.prepend
  · refine ⟨2,?_⟩
    intro i hi
    have p := h (span u+(23-i)) (by omega)
    have last := back_append u [] (23-i)
    rw [List.append_nil] at last
    rw [last,show a-1-↑(span u+(23-i)) = a-↑(span u)-24+↑i by omega] at p
    rw [p]
    have eq : ∀ i : Fin 24, (joint 2).testBit i.val = back [] (23-i.val) := by decide +kernel
    exact eq ⟨i,hi⟩
  · intro i hi
    exact h i (by omega)

/-- The entire preload is independent of the incoming register and data. -/
def left (a : Int) (t : Nat) (v : List Token) : Row := fun i =>
  if i < a-↑(span v)-24 then false else plan t (back v) (a-1-i).toNat

def sample (m : Nat) := 32*m+3

def seed (a : Int) (m : Nat) (q : Weighted.Q) (u : List Weighted.Op) (v : List Token) :=
  encoded a (left a (sample m) v) q u

theorem exterior (a : Int) (m : Nat) (q : Weighted.Q) (u : List Weighted.Op) (v : List Token) :
    (∀ i < a-↑(span v)-24, seed a m q u v i = false) ∧
    ∀ i ≥ a+83+↑(Weighted.cells u), seed a m q u v i = false := by
  obtain ⟨lo,hi⟩ := Countdown.exterior a (left a (sample m) v) q u
  refine ⟨?_,hi⟩
  intro i h
  rw [seed,lo _ (by omega),left,if_pos h]

theorem prepared (a : Int) (m : Nat) (q : Weighted.Q) (u : List Weighted.Op) (v : List Token) :
    Loaded (seed a m q u v) a q u ∧
    Before (seed a m q u v) a (span v+24) (plan (sample m) (back v)) := by
  refine ⟨init _ _ _ _,?_⟩
  intro i hi
  rw [seed,(Countdown.exterior _ _ _ _).1 _ (by omega),left,if_neg (by omega),
     show (a-1-(a-1-↑i)).toNat = i by omega]

def answer (m actual : Nat) : Weighted.Q := if actual = 32*m then 0 else 1

theorem ready {q : Weighted.Q} {u : List Weighted.Op} (a : Int) (m : Nat) (v : List Token)
    (hq : Square.finish u q = 2) (gap : beats u q = 32*m ∨ 32*m+3 ≤ beats u q) :
    Ready (run (seed a m q u v) (tick m)) (a+↑(tick m)) (reg (answer m (beats u q))) v := by
  obtain ⟨h,init⟩ := prepared a m q u v
  have sched : Scheduled (seed a m q u v) a (sample m) := by
    intro i hi
    unfold sample at hi
    rcases gap with earlier | later
    · exact h.extended hq m earlier i hi
    exact h.trace i (by omega)
  have tapes := (init.execute sched).tape v
  rw [show tick m = 12*(32*m+3) by unfold tick; omega]
  refine ⟨tapes,?_⟩
  rcases gap with earlier | later
  · rw [answer,if_pos earlier]
    exact h.final hq m earlier
  · rw [answer,if_neg (by omega)]
    have z := h.trace (32*m+3) later
    rw [Countdown.cycle] at z
    exact z.replace (m:=16) (by decide) slow

end Rule30.Preload
