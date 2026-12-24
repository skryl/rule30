import Rule30.BobbinLogicTailPrimeEpochSwitchScan
import Rule30.BobbinLogicTailPrimeEpochSwitchFlight

/-! Read the word along diagonals of one spacetime diagram. Sweep t
uses position i at tick t+i. Sweep t+1 reads the revised position
one tick later. There is no pause or reset between sweeps. -/

namespace Rule30.WriteChain.Scan

set_option maxHeartbeats 4000000

def front (w : Wave) (c : Bool) (q t : Nat) : Port :=
  (w c t q, w c t (q-1))

def cell (w : Wave) (c : Bool) (q t : Nat) : Cell :=
  (w c t (q+1),w c t (q+2) ^^ w c t (q+1))

def word (w : Wave) (c : Bool) (r t : Nat) : Word := fun i =>
  cell w c (r+2*i) (t+i)

def ports (w : Wave) (c : Bool) (r s : Nat) := fun t => front w c r (s+t)

variable {w : Wave} {r q n : Nat} {x y : Nat → Bool}

theorem transfer (h : Follows w) (c : Bool) (l : 1≤q) (t : Nat) :
    front w c (q+2) (t+1) = send (front w c q t) (cell w c q t) := by
  rw [front,show q+2-1=q-1+2 by omega,h,h,show q-1+2=q+1 by omega,
    show q-1+1=q by omega]
  exact (show ∀a b x y : Bool,
    (localRule y x a,localRule x a b)=send (a,b) (x,y ^^ x) by decide) _ _ _ _

/-- The live two-bit state arriving at every position. -/
theorem diagonal (h : Follows w) (c : Bool) (l : 1≤r) (t i : Nat) :
    flow (front w c r t) (word w c r t) i =
      front w c (r+2*i) (t+i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [flow,ih,show r+2*(i+1)=r+2*i+2 by omega,←Nat.add_assoc,transfer h _ (by omega)]
    rfl

theorem stamped (w : Wave) (c : Bool) (r t i : Nat) :
    word w c r (t+1) i = store (front w c (r+2*(i+1)) (t+(i+1))) := by
  rw [word,cell,front,store,show t+1+i=t+(i+1) by omega,
    show r+2*(i+1)=r+2*i+2 by omega,show r+2*i+2-1=r+2*i+1 by omega]

theorem advance (h : Follows w) (c : Bool) (l : 1≤r) (t : Nat) :
    word w c r (t+1) = sweep (front w c r t) (word w c r t) := by
  funext i
  rw [stamped,←diagonal h c l t (i+1),flow]
  rfl

/-- The entire infinite word evolves by the same deterministic map
at each tick. Its inlet is the two neighboring physical rays. -/
theorem whole (h : Follows w) (c : Bool) (l : 1≤r) (s t : Nat) :
    word w c r (s+t) = evolve (ports w c r s) (word w c r s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [←Nat.add_assoc,advance h c l,ih,evolve]
    rfl

theorem supplied {s : Nat} (a : Commands w r s n x y) (c : Bool)
    (i : Nat) (hi : i<n) : word w c r s i=(x i,y i) := by
  rw [word,cell,(a c i hi).1,(a c i hi).2]
  simp

/-- East-moving rays of the actual binary automaton, with arbitrary
anchor p and either choice of an initial row. -/
def ordinary (rows : Bool → Row) (p : Int) : Wave :=
  fun c t j => Rule30.run (rows c) t (p+↑t-↑j)

theorem follows (rows : Bool → Row) (p : Int) : Follows (ordinary rows p) := by
  intro c t j
  unfold ordinary
  rw [Rule30.run,step]
  congr 2 <;> omega

theorem physical (rows : Bool → Row) (p : Int) (c : Bool) (l : 1≤r) (s t : Nat) :
    let v := ordinary rows p
    word v c r (s+t) = evolve (ports v c r s) (word v c r s) t :=
  whole (follows _ _) c l s t

end Rule30.WriteChain.Scan
