import Rule30.ForwardSliceAdvance

/-!
One pass through increasing depths. In a depth block, two samples
check the primary phase and its companion. A third sample checks
the possible switch to a full clock. All three sites within the
block are determined *before* seeing the block.
-/
namespace Rule30.ForwardSlice
open Rotor.Front.Pair.Compass
open Queue (panel data)
open Pulse (Word)
open CTS (Program Config initial next)
open ForwardQueue (goal)

inductive Stage
  | waiting (c : Control)
  | half (c : Control) (x y : Bool)
  | stopped
  deriving DecidableEq, Repr

def vote (r : Device) (m : Option Nat) (c : Control) (b : Option Bool) :=
  match m with
  | none => b.isNone
  | some i => decide (c.head/3%r.size=i) && (b==some true)

def resume (r : Device) (z : Control × Option Bool) : Stage :=
  match z.2 with
  | none => .stopped
  | some b => .waiting (z.1.move r b)

def complete (r : Device) (m : Option Nat) (z : Control × Option Bool) :=
  (resume r z,vote r m z.1 z.2)

def pulse (r : Device) (f : Source) (m : Option Nat) (k : Nat) : Stage → Stage × Bool
  | .stopped => (.stopped,false)
  | .waiting c =>
    let u := first c.elapsed c.head
    let v := first (c.time c.head) c.head
    if compare f r.P u (c.head+1) k then
      (.half c (f k (r.P*u)) (f k (r.P*v)),false)
    else (.waiting c,false)
  | .half c a b =>
    let u := second c.elapsed c.head
    let v := second (c.time c.head) c.head
    if compare f r.P u (c.head+2) k then
      complete r m (c.resolve (combine a (f k (r.P*u))) (combine b (f k (r.P*v))))
    else (.half c a b,false)

/-- These are all phase arguments that a block can use. On a direct
walk each argument t stands for the single date slot k t. -/
def requests (r : Device) : Stage → List Nat
  | .stopped => []
  | .waiting c =>
    let u := first c.elapsed c.head
    [r.P*u,r.P*(u+2^(c.head+1)),r.P*first (c.time c.head) c.head]
  | .half c _ _ =>
    let u := second c.elapsed c.head
    [r.P*u,r.P*(u+2^(c.head+2)),r.P*second (c.time c.head) c.head]

theorem three (r : Device) (s : Stage) : (requests r s).length≤3 := by
  cases s <;> simp [requests]

theorem localPulse (r : Device) (f g : Source) (m : Option Nat) (k : Nat) (s : Stage)
    (h : ∀ t∈requests r s, f k t=g k t) :
    pulse r f m k s=pulse r g m k s := by
  cases s with
  | stopped => rfl
  | waiting c =>
    simp only [requests,List.mem_cons,List.not_mem_nil,or_false] at h
    simp only [pulse,compare,h _ (.inl rfl),h _ (.inr (.inl rfl)),h _ (.inr (.inr rfl))]
  | half c a b =>
    simp only [requests,List.mem_cons,List.not_mem_nil,or_false] at h
    simp only [pulse,compare,h _ (.inl rfl),h _ (.inr (.inl rfl)),h _ (.inr (.inr rfl))]

def scan (r : Device) (f : Source) (m : Option Nat) : Stage → Nat → Nat → Bool
  | _,_,0 => false
  | s,k,n+1 =>
    let z := pulse r f m k s
    z.2 || scan r f m z.1 (k+1) n

def check (r : Device) (f : Source) (m : Option Nat) (s : Stage) (a n : Nat) :=
  scan r f m s a (n+1-a)

def trial (size d : Nat) (f : Source) (m : Option Nat) (n : Nat) :=
  check (load size d f) f m (.waiting start) (d+1) n

variable {r : Device} {f : Source} {m : Option Nat} {s : Stage} {a n q : Nat}

theorem late (h : n<a) : check r f m s a n=false := by
  rw [check,show n+1-a=0 by omega,scan]

theorem enter (h : a≤n) :
    check r f m s a n=
      ((pulse r f m a s).2 || check r f m (pulse r f m a s).1 (a+1) n) := by
  rw [check,show n+1-a=n+1-(a+1)+1 by omega,scan]
  rfl

theorem quiet (n : Nat) (h : a≤q)
    (g : ∀ k, a≤k → k<q → pulse r f m k s=(s,false)) :
    check r f m s a n=check r f m s q n := by
  induction j : q-a generalizing a with
  | zero => rw [show a=q by omega]
  | succ j ih =>
    by_cases z : a≤n
    · rw [enter z,g a (Nat.le_refl _) (by omega)]
      exact ih (a:=a+1) (by omega) (fun k l e => g k (by omega) e) (by omega)
    rw [late (by omega),late (by omega : n<q)]

theorem inactive (r : Device) (f : Source) (m : Option Nat) (a n : Nat) :
    check r f m .stopped a n=false := by
  unfold check
  generalize n+1-a=b
  induction b generalizing a with
  | zero => rfl
  | succ b ih => simp [scan,pulse,ih]

variable {p : Program} {w : Word} {v : Config p} {z : Control × Option Bool}

theorem Resolved.correct (h : Resolved w v z) (m : Option Nat) :
    vote (device p) m z.1 z.2=true ↔ goal m v := by
  cases m with
  | none =>
    rw [vote,h.head,goal,CTS.halted]
    cases v.tape <;> simp
  | some i =>
    rw [vote,h.head,goal,h.tracked.turn]
    simp [device,Queue.phase]

end Rule30.ForwardSlice
