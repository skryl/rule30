import Rule30.Quad.GliderTallyPending

/-! Programs run on fixed pairs of cards. Times are strictly increasing
even on decrement. At any nonnegative count the microscopic test is
at the same offset from the nominal time, independently of the count. -/
namespace Rule30.Quad.Glider.Tally
open Ruler Packet
open Table (Stable)

inductive Op where
  | inc
  | dec
  | test (a b : Bool)
  | sense (a b : Bool)

def Op.first : Op → Card
  | .inc => .probe false false
  | .dec => .spend
  | .test a b | .sense a b => .probe a b

def Op.second : Op → Card
  | .inc | .sense _ _ => .gain
  | .dec | .test _ _ => .probe true false

def Op.change : Op → Int
  | .inc => 1
  | .dec => -1
  | .test _ _ => 0
  | .sense a b => ↑(answer a b).toNat

def Op.ticks (o : Op) := duration o.first false + duration o.second (value o.first)

theorem Op.cost (o : Op) :
    (↑o.ticks : Int)=3864+46*o.change ∧ o.ticks%46=0 ∧ 3818≤o.ticks := by
  cases o with
  | sense a b | test a b => cases a <;> cases b <;> decide
  | _ => decide

theorem Op.endLow (o : Op) : value o.second=false := by cases o <;> rfl

abbrev Program := Nat → Op

def deck (p : Program) (i : Nat) : Card :=
  if i%2=0 then (p (i/2)).first else (p (i/2)).second

def tail (p : Program) (n : Nat) : Program := fun i => p (n+i)

def count (p : Program) : Nat → Int
  | 0 => 0
  | i+1 => count p i+(p i).change

def elapsed (p : Program) : Nat → Nat
  | 0 => 0
  | i+1 => elapsed p i+(p i).ticks

theorem offset (p : Program) (i : Nat) :
    (↑(elapsed p i) : Int)=3864*↑i+46*count p i ∧ elapsed p i%46=0 ∧ 3818*i≤elapsed p i := by
  induction i with
  | zero => simp [count,elapsed]
  | succ i ih =>
    rw [count,elapsed]
    have := (p i).cost
    omega

theorem tail_add (p : Program) (n m : Nat) : tail (tail p n) m=tail p (n+m) := by
  funext i
  rw [tail,tail,tail,Nat.add_assoc]

theorem deck_rest (p : Program) (n : Nat) : rest (deck p) (2*n)=deck (tail p n) := by
  funext i
  rw [rest,deck,deck,show (2*n+i)%2=i%2 by omega,show (2*n+i)/2=n+i/2 by omega]
  rfl

variable {p : Program} {x : Row} {j : Int} {n t : Nat}

theorem Bank.skipOp (h : Bank x j 0 (deck p)) (n : Nat) :
    Bank x (j-5048*↑n) 0 (deck (Tally.tail p n)) := by
  have a := h.drop (2*n)
  rwa [deck_rest,show j-2524*↑(2*n)=j-5048*↑n by omega] at a

theorem Done.burst (h : Done x j t false (deck p)) (base : Bank x j 0 (deck p))
    (e : t%23=0) : Done x (j-5048) (t+(p 0).ticks) false (deck (tail p 1)) := by
  have a := h.append h.ready.step base e
  have m : (t+duration (deck p 0) false)%23=0 := by
    have r := timing (deck p 0) false
    omega
  have b := a.append a.ready.step base.tail m
  rw [rest_add,show 1+1=2*1 by decide,deck_rest,show j-2524-2524=j-5048 by omega,
    Nat.add_assoc,show deck p 0=(p 0).first from rfl,show rest (deck p) 1 0=(p 0).second from rfl,
    Op.endLow] at b
  exact b

theorem Machine.run (h : Machine x j false (deck p)) (n : Nat) :
    Done x (j-5048*↑n) (elapsed p n) false (deck (tail p n)) := by
  induction n with
  | zero =>
    rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero,elapsed]
    exact ⟨fun _ i => by omega,by rw [origin,show tail p 0=p by funext i;simp [tail]];exact h⟩
  | succ n ih =>
    have g := ih.burst (Bank.skipOp h.bank n) (by have := offset p n;omega)
    rw [tail_add,show tail p n 0=p n from rfl,show j-5048*↑n-5048=j-5048*↑(n+1:Nat) by omega] at g
    exact g

theorem Machine.pending (h : Machine x j false (deck p)) {i : Nat} (eq : count p i=↑n) :
    Pending (frame x (3864*i)) (j-5048*↑i) n (deck (tail p i)) := by
  have a := h.run i
  have b := Bank.skipOp h.bank i
  have e : elapsed p i=3864*i+46*n := by have := offset p i;omega
  rw [e] at a
  refine ⟨(a.atPhase b (3864*i) (by omega)).align (by omega),?_,?_⟩
  · intro k hk
    rw [←add]
    change Has _ _ _ (clock k)
    rw [clock_eq (s:=3864*i+k) (by omega)]
    exact a.quiet _ (by omega)
  rw [←add]
  exact a.ready.mark

theorem Machine.visit (h : Machine x j false (deck p)) {i m : Nat} {a b : Bool}
    (eq : count p i=↑n) (probe : (p i).first=.probe a b) (le : m≤n) :
    Visit (frame x (3864*i+46*m)) (j-5048*↑i) a b (m==n) := by
  rw [add]
  exact (h.pending eq).visit (by exact probe) le

end Rule30.Quad.Glider.Tally
