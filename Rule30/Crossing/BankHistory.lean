import Rule30.Crossing.BankPass

/-!
Every old pair can be recovered from the output history and the
initial state. No copy of the input pairs is needed by the decoder.
In the moving frame, later passes over the same rays give the same
preloads, writes and subsequent reads. This includes a tape of any
finite length in the fixed period-2961 background.
-/
namespace Rule30.PhaseReader.Memory.Route.Banks
open Packet Plan.Packed Routing Strip
open Switch (Pair stage)

def outputs (s : Pair) : List Pair → List Pair
  | [] => []
  | p::ps => route s p :: outputs (route s p) ps

def decode (s : Pair) : List Pair → List Pair
  | [] => []
  | t::ts => route s t :: decode t ts

/-- Sample physical cells at the start of every new round. -/
def trace (x : Row) : Nat → List Pair
  | 0 => []
  | k+1 =>
    let y := Switch.block.turn x
    (y 0,y 4) :: trace y k

def initial (x : Row) : Nat → List Pair
  | 0 => []
  | k+1 =>
    (run x 5 (-37),run x 5 (-33)) :: initial (Switch.block.turn x) k

theorem inverse (s p : Pair) : route s (route s p) = p := by
  obtain ⟨u,v⟩ := s
  obtain ⟨a,b⟩ := p
  cases u <;> cases v <;> cases a <;> cases b <;> decide

theorem recover (s : Pair) (ps : List Pair) : decode s (outputs s ps) = ps := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => rw [outputs,decode,inverse,ih]

theorem complete (s : Pair) (ts : List Pair) : outputs s (decode s ts) = ts := by
  induction ts generalizing s with
  | nil => rfl
  | cons p ps ih => rw [decode,outputs,inverse,ih]

theorem Ready.history {x : Row} {s : Pair} {ps : List Pair} (h : Ready x s ps) :
    initial x ps.length = ps ∧ trace x ps.length = outputs s ps := by
  induction ps generalizing x s with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨a,b⟩ := ih h.next
    have q := physical h
    rw [List.length_cons,initial,trace,outputs,a,b,q.1,q.2.1,h.next.cells.1,h.next.cells.2]
    exact ⟨rfl,rfl⟩

def span (n : Nat) := 6+42*n
def period (n : Nat) := 2^(span n)

theorem returns (x : Row) (blank : ∀ j : Int, 5 < j → x j = false)
    (n k t : Nat) (i : Int) (hi : -42*n ≤ i) :
    front x (t+period n*k) i = front x t i := by
  have once (r : Nat) : front x (r+period n) i = front x r i := by
    have eq (u : Nat) : Cascade.frame x 5 u (5-i) = front x u i := by
      rw [Cascade.frame,front];congr 1;omega
    rw [←eq,←eq]
    exact Cascade.prefix_period x 5 blank (span n) r (5-i) (by unfold span;omega)
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,once,ih]

theorem repeated (x : Row) (blank : ∀ j : Int, 5 < j → x j = false)
    (n k : Nat) :
    let y := front x (period n*k)
    initial y n = initial x n ∧ trace y n = trace x n := by
  let y := front x (period n*k)
  have r (m j : Nat) (le : m+j ≤ n) :
      initial (stage y j) m = initial (stage x j) m ∧
      trace (stage y j) m = trace (stage x j) m := by
    induction m generalizing j with
    | zero => exact ⟨rfl,rfl⟩
    | succ m ih =>
      have q := ih (j+1) (by omega)
      rw [initial,initial,trace,trace,←Switch.stage_step,←Switch.stage_step,q.1,q.2]
      have eq (a : Int) (lo : -37 ≤ a) :
          run (stage y j) 5 a = run (stage x j) 5 a := by
        have p (z : Row) :
            run (stage z j) 5 a = front z (28*j+5) (-42*j+(a-5)) := by
          have e : run (stage z j) 5 a = front (stage z j) 5 (a-5) := by
            rw [front,show a-5+↑(5:Nat)=a by omega]
          rw [e,stage,Connect.local_eq,←combine,atSite]
        rw [p,p,show y=front x (period n*k) from rfl,←combine,Nat.add_comm (period n*k)]
        exact returns x blank n k _ _ (by omega)
      have out (a : Int) (lo : 0 ≤ a) : stage y (j+1) a = stage x (j+1) a := by
        rw [stage,stage,atSite,atSite,show y=front x (period n*k) from rfl,←combine,
          Nat.add_comm (period n*k)]
        exact returns x blank n k _ _ (by omega)
      rw [eq (-37) (by decide),eq (-33) (by decide),out 0 (by decide),out 4 (by decide)]
      exact ⟨rfl,rfl⟩
  have h := r n 0 (by omega)
  rw [Switch.stage_zero,Switch.stage_zero] at h
  exact h

theorem readback (u v : Bool) (ps : List Pair) (k : Nat) :
    let y := front (seed u v ps) (period ps.length*k)
    initial y ps.length = ps ∧ trace y ps.length = outputs (u,v) ps ∧
    decode (u,v) (trace y ps.length) = ps := by
  obtain ⟨p,q⟩ := repeated _ (fixed_tails u v ps).2 ps.length k
  have h := (init u v ps).history
  exact ⟨p.trans h.1,q.trans h.2,by rw [q,h.2,recover]⟩

end Rule30.PhaseReader.Memory.Route.Banks
