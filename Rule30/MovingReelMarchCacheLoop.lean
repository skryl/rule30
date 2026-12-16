import Rule30.MovingReelMarchCachePass

/-!
An arbitrarily long wait closes onto the original port. In the ring
the same block consumes the generated output infinitely often.
-/
namespace Rule30.MovingReel.March.Cache
open Drive (Command Program boot skip)
open Center.Reverse (word)

def instruction (k : Nat) (op : Bool) (j : Nat) : Command :=
  if j=0 then transfer op else if j=1 then store else if j<k+2 then keep else sense

def Cycle (p : Program) (i k : Nat) (op : Bool) :=
  ∀j<k+3,p (i+j)=some (instruction k op j)

def blink : Nat → Bool
  | 0 => false
  | i+1 => !(blink i)

def ring (k : Nat) (op : Bool) : Program := fun i=>some (instruction k op (i%(k+3)))

def state (b op : Bool) : Nat → Bool
  | 0 => b
  | i+1 => state b op i ^^ op

variable {p : Program} {z : Row} {i k : Nat} {b op : Bool}

theorem Cycle.launch (s : Cycle p i k op) (a : At p z i 13 (port b)) :
    At p z (i+1) 13 (register (b ^^ op)) := by
  apply a.transferStep
  simpa only [Nat.add_zero] using s 0 (by omega)

theorem Cycle.waiting (s : Cycle p i k op) (a : At p z i 13 (port b)) (j : Nat) (l : j≤k) :
    At p z (i+2+j) 19 (hidden (b ^^ op) (blink j)) := by
  induction j with
  | zero =>
    apply (s.launch a).storeStep
    exact s 1 (by omega)
  | succ j ih =>
    have e := s (2+j) (by omega)
    rw [←Nat.add_assoc,instruction,if_neg (by omega),if_neg (by omega),if_pos (by omega)] at e
    exact (ih (by omega)).keepStep e

theorem Cycle.resume (s : Cycle p i k op) (a : At p z i 13 (port b)) :
    At p z (i+(k+3)) 13 (port (b ^^ op)) := by
  have e := s (2+k) (by omega)
  rw [←Nat.add_assoc,instruction,if_neg (by omega),if_neg (by omega),if_neg (by omega)] at e
  rw [show i+(k+3)=i+2+k+1 by omega]
  exact (s.waiting a k (Nat.le_refl _)).senseStep e

theorem Cycle.feedback (s : Cycle p i k op) (a : At p z i 13 (port b)) :
    run z (26*(i+(k+3))) (position (i+(k+3))+12)=
      (run z (26*i) (position i+12) ^^ op) := by
  rw [(s.resume a).literal,a.literal]

theorem ringCycle (k : Nat) (op : Bool) (n : Nat) : Cycle (ring k op) (n*(k+3)) k op := by
  intro j l
  rw [ring,Nat.mul_comm n,Nat.mul_add_mod,Nat.mod_eq_of_lt l]

theorem forever (a : word z 0 13=port b) (k : Nat) (op : Bool) (n : Nat) :
    At (ring k op) (boot (ring k op) z) (n*(k+3)) 13 (port (state b op n)) := by
  induction n with
  | zero => rw [Nat.zero_mul];exact At.start a _
  | succ n ih =>
    rw [Nat.succ_mul,state]
    exact (ringCycle k op n).resume ih

theorem exterior (a : word z 0 13=port b) (k : Nat) (op : Bool) :
    ∃s r : Nat,0<r ∧ s+r≤2^(52*(k+3)) ∧
      ∀y j,j≤(-1:Int)-39*↑(k+3:Nat)-s → boot (ring k op) y (j-r)=boot (ring k op) y j := by
  have lo := (forever a k op 0).west
  have hi := (forever a k op 1).west
  rw [Nat.zero_mul] at lo
  rw [Nat.one_mul] at hi
  have e : Drive.Period (ring k op) 0 (k+3) := by
    refine ⟨by omega,?_⟩
    funext j
    simp only [skip,ring,Nat.zero_add,Nat.add_mod_left]
  rw [←Nat.zero_add (k+3)] at hi
  simpa only [Nat.zero_add] using Drive.common e lo hi

end Rule30.MovingReel.March.Cache
