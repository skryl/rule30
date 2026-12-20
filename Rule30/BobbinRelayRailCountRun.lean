import Rule30.BobbinRelayRailCountFeed

/-!
An unbounded register of consecutive ones since the last zero.
Each instruction has the same cost in rays and scan depth. A family
of predetermined physical samples distinguishes every attainable
count. The sample for zero is one site at one time.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Stream
open RingScan Carry Shadow.Control
set_option Elab.async false

def seed (f : Program) := init (feed f 0)

def update (f : Program) (j a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => select (update f j a k) (f (j+k))

def value (f : Program) (j : Nat) := update f 0 0 j
def width (j : Nat) := 7+60*j
def bound (j : Nat) := width j+60
def clock (j r : Nat) := date (bound j) (8*j+8+7*r)
def place (j r : Nat) : Int := ↑(clock j r)-↑(width j-1 : Nat)

theorem step (f : Program) (j : Nat) : value f (j+1)=select (value f j) (f j) := by
  rw [value,update,Nat.zero_add];rfl

theorem fits (f : Program) (j : Nat) : value f j≤j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => rw [step,select];split <;> omega

theorem grows (j : Nat) : value (fun _ => true) j=j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [step,ih];rfl

theorem forward {x : Tape} {n j a : Nat} {f : Program}
    (h : Ready x n a (feed f j)) (k : Nat) :
    Ready (passes x (8*k)) (n+60*k) (update f j a k) (feed f (j+k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [expose f (j+k)] at ih
    rw [show 8*(k+1)=8*k+8 by omega,passes_add,
      show n+60*(k+1)=n+60*k+60 by omega,update]
    exact (choose ih).2

theorem reached (f : Program) (j : Nat) :
    Ready (passes (seed f) (8*j)) (width j) (value f j) (feed f j) := by
  simpa only [Nat.zero_add] using forward (j:=0) (f:=f) (start (feed f 0)) j

theorem marker {x : Tape} {n k : Nat} (h : Counter.Holds x (n+1) k) (r : Nat) (l : r≤k) :
    passes x (8+7*r) n=(k==r) := by
  induction r generalizing x k with
  | zero => exact h.test
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Counter.Holds,show length (k+1)=7+length k by unfold length;omega,
        join,more] at h
      have a := (List.append_inj h (Counter.size _ _ 7)).2
      rw [show 8+7*(r+1)=7+(8+7*r) by omega,passes_add]
      rw [ih a (by omega)]
      by_cases e : k=r <;> simp [e]

theorem sampled (f : Program) (j r : Nat) (l : r≤value f j) :
    run (row (seed f)) (clock j r) (place j r)=(value f j==r) := by
  have h := (reached f j).profile
  rw [show width j=width j-1+1 by unfold width;omega] at h
  have a := marker h r l
  have le := fits f j
  rw [←passes_add,show 8*j+(8+7*r)=8*j+8+7*r by omega] at a
  have e := observe (seed f) (bound j) (8*j+8+7*r) (width j-1)
    (by unfold bound width;omega) (by unfold bound width;omega)
  simpa only [clock,place,atTime,Cascade.frame,Int.zero_add] using e.trans a

theorem zeroTest (f : Program) (j : Nat) :
    run (row (seed f)) (clock j 0) (place j 0)=(value f j==0) :=
  sampled _ _ _ (by omega)

theorem singleOrbit (j r : Nat) (l : r≤j) :
    run (row (init stock)) (clock j r) (place j r)=(j==r) := by
  have e := sampled (fun _ => true) j r (by rwa [grows])
  rwa [seed,constant,grows] at e

theorem order (j r s : Nat) (l : s≤j+1) :
    clock j r<clock (j+1) s := by
  have a : clock j r≤clock j 0 := by unfold clock date;omega
  apply Nat.lt_of_le_of_lt a
  rw [clock,clock,show 8*(j+1)+8+7*s=8*j+8+7*0+(8+7*s) by omega]
  exact (Rec.elapsed stock _ _ _ _ 0 (by unfold bound width;omega)
    (by unfold bound width;omega) (by unfold bound width;omega)).1

theorem background {f : Program} {k : Nat} (e : ∀ j≥k,f j=true)
    (i : Nat) (h : 7+76*k≤i) : seed f i=init stock i := by
  rw [seed,init,init,Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega),
    Counter.background e _ (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Stream
