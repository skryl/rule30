import Rule30.BobbinRelayRailTwinStageLatchRetime

/-!
The active and dormant records give exactly the same 23 inverse pulses
at the new cut. A later decision in a train of these exact records is
therefore already committed in the initial western stock. The first
differing choice requires an input difference at a specific ray even
when the two eastern data tapes are completely unrelated.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch.Stock
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def plate (b : Bool) : Tape := (if b then special else Stage.bits).testBit
def period := train pulse [] 23
structure Loaded (x : Tape) (n : Nat) (b : Bool) : Prop where
  shape : Window x n 2932 (plate b)
  signal : trace x (n+2932) 345=period

def Path (x : Tape) (n : Nat) (f : Nat → Bool) (k : Nat) :=
  ∀ i≤k, Loaded (passes x (345*i)) (n+2932*i) (f i)

def Prefix (x y : Tape) (n m d : Nat) := ∀ i<d, x (n+i)=y (m+i)
def First (x y : Tape) (n m d : Nat) := Prefix x y n m d ∧ x (n+d)≠y (m+d)

variable {x y : Tape} {n m d k : Nat} {a b : Bool} {f g : Nat → Bool}

theorem inverse (x : Tape) (n k : Nat) :
    drop (passes x k) n=Repeat.unscan (trace x n k) (drop x n) := by
  have h := Repeat.before (passes x k) n k
  rw [cancel] at h
  rw [h,Repeat.unpacked]

theorem equivalent (k : Nat) (h : trace x n k=trace y m k) :
    Prefix (passes x k) (passes y k) n m d ↔ Prefix x y n m d := by
  change (∀i<d,drop (passes x k) n i=drop (passes y k) m i) ↔
    (∀i<d,drop x n i=drop y m i)
  rw [inverse,inverse,h]
  refine ⟨fun p => ?_, fun p => Zero.Cycle.undo p _⟩
  have r := fillLocalMany p (trace y m k)
  rwa [Repeat.packed,Repeat.packed] at r

theorem first_iff : First x y n m d ↔ Prefix x y n m d ∧ ¬Prefix x y n m (d+1) := by
  constructor
  · exact fun ⟨p,q⟩ => ⟨p,fun r => q (r _ (by omega))⟩
  intro ⟨p,q⟩
  refine ⟨p,fun e => q ?_⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|l
  · exact e
  · exact p i l

theorem slide (k : Nat) (h : trace x n k=trace y m k) :
    First (passes x k) (passes y k) n m d ↔ First x y n m d := by
  rw [first_iff,first_iff,equivalent k h,equivalent k h]

theorem join (p : Prefix x y n m d) (h : First x y (n+d) (m+d) k) :
    First x y n m (d+k) := by
  refine ⟨?_,by rw [←Nat.add_assoc,←Nat.add_assoc]; exact h.2⟩
  intro i hi
  by_cases l : i<d
  · exact p i l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show d≤i by omega)
  rw [←Nat.add_assoc,←Nat.add_assoc]
  exact h.1 _ (by omega)

theorem mismatch (u : Loaded x n a) (v : Loaded y m b) (h : a≠b) :
    First x y n m 1 := by
  constructor
  · intro i hi
    have z : i=0 := by omega
    rw [z,u.shape _ (by decide),v.shape _ (by decide)]
    cases a <;> cases b <;> decide
  rw [u.shape _ (by decide),v.shape _ (by decide)]
  cases a <;> cases b <;> first | contradiction | decide

theorem tail (p : Path x n f (k+1)) :
    Path (passes x 345) (n+2932) (fun i => f (i+1)) k := by
  intro i hi
  have h := p (i+1) (by omega)
  rw [show 345*(i+1)=345+345*i by omega,passes_add,
    show n+2932*(i+1)=n+2932+2932*i by omega] at h
  exact h

theorem differ (p : Path x n f k) (q : Path y m g k) (prior : ∀ i<k,f i=g i)
    (h : f k≠g k) : First x y n m (2932*k+1) := by
  induction k generalizing x y n m f g with
  | zero => exact mismatch (p 0 (by omega)) (q 0 (by omega)) h
  | succ k ih =>
    have r := ih (tail p) (tail q) (fun i l => prior _ (by omega)) h
    have u : Loaded x n (f 0) := p 0 (by omega)
    have v : Loaded y m (g 0) := q 0 (by omega)
    rw [show 2932*(k+1)+1=2932+(2932*k+1) by omega]
    apply join _ ((slide 345 (u.signal.trans v.signal.symm)).mp r)
    intro i l
    rw [u.shape _ l,v.shape _ l,prior _ (by omega)]

/-- Both rows are taken 26 ticks before the gate, at the physical supply
    phase. Even a difference in the eastern data cannot hide the exact
    first differing stock cell. -/
theorem raw (p : Path x n f k) (q : Path y m g k) (prior : ∀ i<k,f i=g i)
    (h : f k≠g k) (wx : Window (passes x 26) n 2932 program)
    (wy : Window (passes y 26) m 2932 program) (l : 0<k) :
    First (passes x 26) (passes y 26) n m (2932*k+1) := by
  cases k with
  | zero => omega
  | succ k =>
    have r := differ (tail p) (tail q) (fun i t => prior _ (by omega)) h
    have u : Loaded x n (f 0) := p 0 (by omega)
    have v : Loaded y m (g 0) := q 0 (by omega)
    have s := u.signal.trans v.signal.symm
    have e : trace x (n+2932) 26=trace y (m+2932) 26 := by
      rw [show 345=26+319 by decide,Profile.join,Profile.join] at s
      exact (List.append_inj s ((size _ _ _).trans (size _ _ _).symm)).1
    rw [show 2932*(k+1)+1=2932+(2932*k+1) by omega]
    apply join _ ((slide 26 e).mpr ((slide 345 s).mp r))
    exact fun i t => (wx i t).trans (wy i t).symm

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch.Stock
