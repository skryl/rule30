import Rule30.BobbinLogicTailPrimeEpochSwitchReach

/-!
Every finite raw prefix is periodic from the outset under the
autonomous command. At any target a disagreement between two
hold/flip requests therefore produces a recurring visit with
equal old bits and opposite new bits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

/-- Doubling a prefix return restores the next bit as well. -/
theorem prefix_period (w : Tape) (n : Nat) :
    Same n (visit false w (2^n)) w := by
  induction n with
  | zero => intro j l;omega
  | succ n ih =>
    let a := visit false w (2^n)
    have e := toggle_same ih (time (2^n)) 0
    change (visit false a (2^n) n ^^ visit false a 0 n)=
      (a n ^^ visit false w 0 n) at e
    rw [Switch.start,Switch.start] at e
    rw [Nat.pow_succ,Nat.mul_two,iterate]
    intro j l
    by_cases z : j=n
    · subst j
      exact (show ∀x y z : Bool,(x ^^ y)=(y ^^ z) → x=z by decide) _ _ _ e
    have b := (retained false _ _ (time (2^n)) _).mpr ih
    exact (b j (by omega)).trans (ih j (by omega))

theorem prefix_laps (w : Tape) (n j k : Nat) :
    Same n (visit false w (j+2^n*k)) (visit false w j) := by
  induction k with
  | zero => simp only [Nat.mul_zero,Nat.add_zero];exact fun _ _ => rfl
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,iterate]
    exact ((retained false _ _ _ _).mpr (prefix_period w n)).trans ih

def site (R : Nat → Nat) (i m : Nat) := R (i+(m+2))
def period (R : Nat → Nat) (i m : Nat) := 2^(site R i m+1)

theorem cycle (w : Tape) (R : Nat → Nat) (i m t j : Nat) :
    trace w R i 0 (t+period R i m*j) m=trace w R i 0 t m := by
  let d := site R i m
  let k := stage (2^i*(4*t)+Chain.delay i)
  have a : stage (2^i*(4*(t+period R i m*j))+Chain.delay i)=
      k+2^(d+1)*(16*(2^i*(4*j))) := by
    unfold k stage
    have h : 16*(2^i*(4*(period R i m*j)))=2^(d+1)*(16*(2^i*(4*j))) := by
      rw [Nat.mul_left_comm 4 _ j,Nat.mul_left_comm (2^i),Nat.mul_left_comm 16]
      rfl
    rw [Nat.mul_add 4,Nat.mul_add (2^i),Nat.mul_add 16,Nat.mul_add 16,Nat.mul_add 16]
    omega
  rw [direct,Split.rows,Split.rows,Nat.add_zero,Nat.add_zero,entry,entry,atGate,atGate,a]
  exact prefix_laps w (d+1) k _ d (by omega)

def request (w : Tape) (R : Nat → Nat) (i m t : Nat) :=
  trace w R i 0 t m ^^ trace w R i 0 (t+1) m

private theorem separate (u v : Nat → Bool) (a b : Nat) (l : a≤b)
    (h : u a=v a) (e : u b≠v b) :
    ∃t,a≤t ∧ t<b ∧ u t=v t ∧ u (t+1)≠v (t+1) := by
  induction b with
  | zero =>
    have z : a=0 := by omega
    subst a;contradiction
  | succ b ih =>
    have z : a≠b+1 := by intro q;subst a;contradiction
    by_cases p : u b=v b
    · exact ⟨b,by omega,by omega,p,e⟩
    obtain ⟨t,u,v,w⟩ := ih (by omega) p
    exact ⟨t,u,by omega,w⟩

variable {a b : Tape} {R : Nat → Nat} {i m t : Nat}

/-- Within one period of any divergent decision, one of the
    disagreements is witnessed on equal old targets. -/
theorem equal_old (e : request a R i m t≠request b R i m t) :
    ∃q,t≤q ∧ q<t+period R i m ∧ trace a R i 0 q m=trace b R i 0 q m ∧
      trace a R i 0 (q+1) m≠trace b R i 0 (q+1) m := by
  let u := fun k => trace a R i 0 k m
  let v := fun k => trace b R i 0 k m
  have h : (u t=v t) ↔ (u (t+1)≠v (t+1)) :=
    (show ∀a b c d : Bool,(a ^^ b)≠(c ^^ d) → (a=c ↔ b≠d) by decide) _ _ _ _ e
  have p : 0<period R i m := Nat.two_pow_pos _
  by_cases x : u t=v t
  · exact ⟨t,by omega,by omega,x,h.mp x⟩
  have z : u (t+period R i m)≠v (t+period R i m) := by
    unfold u v
    simpa only [Nat.mul_one,cycle] using
      (show trace a R i 0 (t+period R i m*1) m≠trace b R i 0 (t+period R i m*1) m by
        rw [cycle,cycle];exact x)
  have w : u (t+1)=v (t+1) := Classical.byContradiction (fun q => x (h.mpr q))
  obtain ⟨q,c,d,r⟩ := separate u v (t+1) (t+period R i m) (by omega) w z
  exact ⟨q,by omega,d,r⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
