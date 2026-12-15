import Rule30.CompassQueueFlareKeyQueue

/-! Install a key at a specified later time while retaining the entire
moving upper ray of the supplied row. The synthesis takes a time.
The all-prior guard theorem and the physical alarm take no such input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
open Center (word_bit)
open Center.Reverse (word short)
open Quick.Seven.Library.Steer.Back (repair restore)

def destination (x : Row) (t n : Nat) (b : Bool) : Row := fun i =>
  if i<address n then bit (37+(i-address n))
  else if i<tap n then (label (index b)).testBit (i-address n).toNat
  else run x t i

def load (x : Row) (t n : Nat) (b : Bool) :=
  repair x t (tap n-1) (destination x t n b)

theorem reaches (x : Row) (t n : Nat) (b : Bool) :
    run (load x t n b) t=destination x t n b ∧
    ∀ u≤t,∀ i>tap n-1-↑t+↑u, run (load x t n b) u i=run x u i := by
  apply restore
  intro i hi
  rw [destination,if_neg (by unfold tap at hi;omega),if_neg (by omega)]

theorem opens (x : Row) (t n : Nat) (b : Bool) : Open (run (load x t n b) t) n b := by
  rw [(reaches ..).1]
  constructor
  · intro i hi
    rw [destination,if_pos hi,show phase (index b)=37 by cases b <;> rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases g : i<17
  · rw [word_bit _ _ g,destination,if_neg (by omega),if_pos (by unfold tap;omega),
      show (address n+↑i-address n).toNat=i by omega]
  have f := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt g)
  have s : label (index b)<2^17 := by cases b <;> decide
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) f),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le s f)]

theorem saved (x : Row) (t n : Nat) (b : Bool) (u : Nat) (i : Int)
    (l : tap n-↑t+↑u≤i) : run (load x t n b) u i=run x u i := by
  induction u generalizing i with
  | zero => exact (reaches x t n b).2 0 (by omega) _ (by omega)
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

variable {x : Row} {n t : Nat} {b : Bool}

theorem exterior (h : Open (run x t) n b) (f : 26*↑t+50≤3*address n)
    (g : (n+3*t)%11=10) : Base x (site 0) 47 := by
  obtain ⟨a,j,p,e⟩ := displacement h
  have l : -11≤correction j := by unfold correction;repeat' first | split | omega
  rw [show correction (index b)=0 by cases b <;> rfl] at e
  have w := Back.past (base h)
  intro i hi
  let k := i-143*(↑t+1)
  have z : k<address n-32*↑t := by unfold k site at *;omega
  have y : site 0≤a := by unfold site;omega
  rw [p.1 i (by omega),same (i:=phase j+(i-a)) (j:=phase j+(k-a)) (by unfold k;omega),
    ←p.1 k (by unfold k;omega),w _ z]
  exact same (by unfold k site address gate;omega)

theorem initial (x : Row) (t n : Nat) (b : Bool) (f : 26*↑t+50≤3*address n)
    (g : (n+3*t)%11=10) : Base (load x t n b) (site 0) 47 :=
  exterior (opens ..) f g

theorem starting (h : Base x (site 0) 47) : begins x := by
  refine ⟨40,?_⟩
  intro i hi
  rw [h i (by unfold site;omega)]
  congr 1
  unfold site
  omega

theorem report (x : Row) (t n : Nat) (b : Bool) (f : 26*↑t+50≤3*address n)
    (g : (n+3*t)%11=10) : rings (load x t n b) ↔ run x t (tap n)=b := by
  rw [exact (starting (initial x t n b f g)) (opens ..),saved _ _ _ _ _ _ (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
