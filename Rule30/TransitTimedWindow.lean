import Rule30.TransitTimedRay

/-!
A window opens for S = 2^i strobes. The first test uses one moving
ray, with one sample per ordinary tick. At most one start passes.
Its second test reads one bit 2S strobes after the start.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Timed
open Queue (Panel)
open HeadPilot (live)

def Calibrated (q : Panel) (x : Row) (n : Nat) : Prop :=
  ∀ d j, flash q j (q.after x d)=true ↔ ∃ k, n+1+d=2^j*k ∧ k%2=1

theorem tap (q : Panel) (s j : Nat) :
    q.touch (q.stream s) j ↔ ∃ k, s=2^j*k ∧ k%2=1 := by
  rw [Queue.Panel.touch,q.reset]
  constructor
  · rintro ⟨⟨k,rfl⟩,h⟩
    rw [q.active,decide_eq_true_eq] at h
    exact ⟨k,rfl,h⟩
  rintro ⟨k,rfl,h⟩
  exact ⟨Nat.dvd_mul_right ..,by rw [q.active,decide_eq_true_eq];exact h⟩

theorem plain (q : Panel) (n : Nat) : Calibrated q (q.stream (n+1)) n := by
  intro d j
  rw [q.clock,sight ((q.reset _ 0).mpr (Nat.one_dvd _)),tap]

theorem carrier (n : Nat) : Calibrated HeadPilot.q (live (n+1)) n := by
  intro d j
  rw [Ring.advance,sight ((Ring.reset _ 0).mpr (Nat.one_dvd _)),
    ←tap,Queue.Panel.touch,Queue.Panel.touch,Ring.reset,
    HeadPilot.q.reset,Ring.lower _ _ (Ring.left _)]

def Window (i a d : Nat) := 2^i*a≤d+2^i ∧ d<2^i*a

theorem locate {i a d n k : Nat} (w : Window i a d)
    (e : n+1+d=2^i*k) : k=n/2^i+a := by
  have g := Nat.mod_add_div n (2^i)
  have h := Nat.mod_lt n (Nat.two_pow_pos i)
  unfold Window at w
  by_cases lo : k<n/2^i+a
  · have t := Nat.mul_le_mul_left (2^i) (show k+1≤n/2^i+a from lo)
    rw [Nat.mul_succ,Nat.mul_add] at t
    omega
  by_cases hi : k>n/2^i+a
  · have t := Nat.mul_le_mul_left (2^i) (show n/2^i+a+1≤k from hi)
    rw [Nat.mul_succ,Nat.mul_add] at t
    omega
  omega

theorem present (n i a : Nat) (p : 0<a) :
    ∃ d, Window i a d ∧ n+1+d=2^i*(n/2^i+a) := by
  have q := Nat.mod_add_div n (2^i)
  have h := Nat.mod_lt n (Nat.two_pow_pos i)
  have t := Nat.le_mul_of_pos_right (2^i) p
  refine ⟨2^i*a-1-n%2^i,?_,?_⟩
  · unfold Window;omega
  rw [Nat.mul_add];omega

def lit (q : Panel) (x : Row) (i d : Nat) :=
  flash q (i+1) (q.after x d)

theorem pulse {q : Panel} {x : Row} {n i a d : Nat}
    (p : Calibrated q x n) (w : Window i a d) :
    lit q x i d=true ↔
      n+1+d=2^i*(n/2^i+a) ∧ (n/2^i+a)%4=2 := by
  rw [lit,p,Nat.pow_succ]
  constructor
  · rintro ⟨k,e,h⟩
    rw [Nat.mul_assoc] at e
    rw [←locate w e]
    exact ⟨e,by omega⟩
  rintro ⟨e,h⟩
  refine ⟨(n/2^i+a)/2,?_,by omega⟩
  rw [Nat.mul_assoc,show 2*((n/2^i+a)/2)=n/2^i+a by omega,e]

theorem unique {q : Panel} {x : Row} {n i a d u : Nat}
    (p : Calibrated q x n) (w : Window i a d) (g : Window i a u)
    (b : lit q x i d=true) (c : lit q x i u=true) : d=u := by
  have := ((pulse p w).mp b).1
  have := ((pulse p g).mp c).1
  omega

def readAt (q : Panel) (x : Row) (i : Nat) (r : Int) (d : Nat) :=
  q.after x (d+2^i*2) r

def watch (q : Panel) (x : Row) (i a : Nat) (r : Int) (early : Nat → Bool) :=
  (List.range (2^i*a)).any fun d =>
    decide (2^i*a≤d+2^i) && early d && lit q x i d && readAt q x i r d

theorem test (q : Panel) (x : Row) (i a : Nat) (r : Int) (early : Nat → Bool) :
    watch q x i a r early=true ↔
      ∃ d, Window i a d ∧ early d=true ∧ lit q x i d=true ∧ readAt q x i r d=true := by
  simp only [watch,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,Window]
  constructor
  · rintro ⟨d,b,⟨⟨c,e⟩,l⟩,f⟩
    exact ⟨d,⟨c,b⟩,e,l,f⟩
  rintro ⟨d,⟨c,b⟩,e,l,f⟩
  exact ⟨d,b,⟨⟨c,e⟩,l⟩,f⟩

theorem before (q : Panel) (i d : Nat) :
    q.P*d+span q (i+1)<q.P*(d+2^i*2) := by
  rw [Nat.mul_add];exact Nat.add_lt_add_left (promptly q i) _

end Rule30.Rotor.Front.Pair.Compass.Timed
