import Rule30.BobbinRelayRailHiddenPhysical

/-!
Vertical profiles of arbitrary depth. A single horizontal pass suffices
to advance all of the inverse-scan carries across any finite record.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile
open RingScan Carry Shadow.Control
set_option Elab.async false

abbrev Trace := List Carry

def trace (x : Tape) (n : Nat) : Nat → Trace
  | 0 => []
  | k+1 => state x n :: trace (scan x) n k

def cross : Trace → Bool → Trace
  | [],_ => []
  | q::qs,b => q.next b :: cross qs (q.next b).bit

def walk (t : Trace) (s : Tape) : Nat → Trace
  | 0 => t
  | i+1 => cross (walk t s i) (s i)

theorem one (x : Tape) (n k : Nat) :
    trace x (n+1) k=cross (trace x n k) (x n) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [trace,trace,cross,ih];rfl

theorem step (x : Tape) (n k i : Nat) :
    trace x (n+i) k=walk (trace x n k) (drop x n) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [←Nat.add_assoc,one,ih,walk];rfl

theorem cover {x y : Tape} {n : Nat} (e : ∀ i<n,x i=y i) (t : Trace) :
    walk t x n=walk t y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,walk,ih (fun _ l => e _ (by omega)),e _ (by omega)]

theorem join (x : Tape) (n k l : Nat) :
    trace x n (k+l)=trace x n k ++ trace (passes x k) n l := by
  induction k generalizing x with
  | zero => simp [trace,passes]
  | succ k ih =>
    rw [Nat.succ_add,trace,trace,ih,List.cons_append,show k+1=1+k by omega,passes_add x 1 k]
    rfl

def trits (q : Signal) : Trace := [q.1,q.2.1,q.2.2]

theorem triple (x : Tape) (n : Nat) : trace x n 3=trits (inlet x n) := rfl

theorem injective {q r : Signal} (e : trits q=trits r) : q=r := by
  rcases q with ⟨a,b,c⟩
  rcases r with ⟨d,f,g⟩
  simp [trits] at e
  obtain ⟨rfl,rfl,rfl⟩ := e
  rfl

theorem front {x : Tape} {n k : Nat} {q : Signal} {t : Trace}
    (h : trace x n (3+k)=trits q ++ t) :
    inlet x n=q ∧ trace (passes x 3) n k=t := by
  rw [join,triple] at h
  simp only [trits,List.cons_append,List.nil_append,List.cons.injEq] at h
  exact ⟨injective (by simp [trits,h]),h.2.2.2⟩

theorem rear {x : Tape} {n k : Nat} {u : Trace} (h : trace x n (3+k)=u) :
    trace (passes x 3) n (3+k)=u.drop 3 ++ trits (inlet (passes x (3+k)) n) := by
  subst u
  rw [Nat.add_comm 3 k,join (passes x 3),triple,←passes_add,
    Nat.add_comm k 3,join x n 3 k,triple]
  simp [trits]

theorem begin (x : Tape) (k : Nat) : trace x 0 k=List.replicate k cold := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [trace,ih,List.replicate_succ];rfl

theorem launch {x y : Tape} {n : Nat} (e : ∀ i<n,x i=y i) (k : Nat) :
    trace x n k=walk (List.replicate k cold) y n := by
  have h := step x 0 k n
  rw [Nat.zero_add,begin,Hidden.zero,cover e] at h
  exact h

def fillTrace : Trace → Tape → Tape
  | [],x => x
  | q::qs,x => fill q (fillTrace qs x)

theorem restore {x s : Tape} {n k : Nat} (t : Trace)
    (h : trace x n k=t) (e : drop x n=fillTrace t s) :
    drop (passes x k) n=s := by
  subst t
  induction k generalizing x with
  | zero => exact e
  | succ k ih =>
    rw [trace,fillTrace] at e
    rw [show k+1=1+k by omega,passes_add x 1 k]
    exact ih (x:=scan x) (by rw [handover,e,unpack])

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile
