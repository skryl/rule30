import Rule30.DoubleRelayOrbitTransfer

/-!
Choose a natural X and an independent starting phase Y. Every launch
recomputes the full X test. An odometer read from the launch strip
recovers Y+n. The emitted signal controls whether the signed writes
give that value or its complement. All samples for an initialized
phase can be taken after initialization.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit
open Ruler

def input (a k b : Nat) := frame (seed a k) (cadence k*b)
def round (a k b n : Nat) := frame (input a k b) (cadence k*n)
def emitted (a k b n : Nat) : Row :=
  fun j => frame (round a k b n) (lag k) (j-base k)

theorem combine (a k b n : Nat) : round a k b n=input a k (b+n) := by
  rw [round,input,input,Nat.mul_add,Ruler.add]

theorem equal (a k b n : Nat) (j : Int) (hj : -base k≤j) :
    round a k b n j=seed a k j := by
  rw [combine,input]
  simpa [Ruler.origin] using loadedAgain a k (b+n) 0 j hj

private theorem readEq {x y : Row} {k : Nat} (v : ∀ j≥ -(18*(k:Int)), x j=y j) (t : Nat) :
    amount (run x) t k=amount (run y) t k := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    have u : sample (run x) t=sample (run y) t := by
      apply light_cone
      intro j hj _
      exact v _ (by omega)
    have r (j : Int) (hj : j≥ -(18*(k:Int))) : next x j=next y j := by
      apply light_cone
      intro s hs _
      exact v _ (by omega)
    rw [amount,amount,u,tailRun,tailRun,ih r]

variable {a k : Nat}

/-- Five data samples and a raw decision cell on every launch. -/
theorem repeated (fa : a<2^k) (b n : Nat) :
    let z := run (round a k b n)
    amount z 0 k=a ∧ amount z 2 k=amount z 4 k ∧ amount z 3 k=a ∧
    amount z 4 k+1=a+2^k*(decide (a=0)).toNat ∧ amount z 5 k=a ∧
    terminal z k 3=decide (a=0) := by
  obtain ⟨p,s,u,v⟩ := (loaded a k).run fa
  have e (j : Int) (hj : j≥ -(18*(k:Int))) := equal a k b n j (by unfold base;omega)
  have t : terminal (run (round a k b n)) k 3=terminal (run (seed a k)) k 3 := by
    apply light_cone
    intro j hj _
    exact e _ (by omega)
  dsimp only
  rw [readEq e 0,readEq e 2,readEq e 3,readEq e 4,readEq e 5,t]
  exact ⟨p,s,u,by simpa [flag] using v.debit,v.value,by simpa [flag] using v.packet.raw⟩

theorem emit (fa : a<2^k) (b n : Nat) : emitted a k b n=(install fa).phase (b+n) := by
  funext j
  rw [emitted,combine,input,←Ruler.add,Nat.add_comm]
  have f := launchPhase a k (b+n) 0 j
  rw [Ruler.origin,Nat.add_zero] at f
  exact f.symm

theorem phase (fa : a<2^k) (b n w : Nat) :
    (install fa).clock.decode id (read (emitted a k b n)) w=(b+n)%2^w := by
  rw [emit fa]
  exact (install fa).decode _ _

def after (m i : Nat) := recent m i+2^i
def atDate (k b n i : Nat) (c : Rig) :=
  lag k+cadence k*(after (b+n) i-b)+(c.arrival i+delay (c.side i))

theorem later (k b n i : Nat) (c : Rig) : cadence k*n<atDate k b n i c := by
  have e : n<after (b+n) i-b := by
    have := recentTime (b+n) i
    unfold after;omega
  have f := Nat.mul_lt_mul_of_pos_left e (show 0<cadence k from Nat.two_pow_pos _)
  unfold atDate;omega

/-- Use the next active write for this digit. Its known complement
removes the one intervening toggle. No pre-initialization row is read. -/
theorem forward (fa : a<2^k) (b n i : Nat) :
    let c := install fa
    let t := atDate k b n i c
    ((!run (input a k b) t (c.tap i-base k+t)) ^^ c.bias i) =
      ((b+n).testBit i ^^ decide (a=0)) := by
  let c := install fa
  let m := (b+n)/2^i
  let r := c.arrival i+delay (c.side i)
  have v : c.out (after (b+n) i) i=(!(c.actual (b+n) i)) := by
    rw [after,recent,←Nat.mul_succ,c.update,Rig.actual,recent,c.update]
    change (decide ((m+1)%2=1) ^^ c.q)=(!(decide (m%2=1) ^^ c.q))
    by_cases e : m%2=1
    · simp [e,show ¬(m+1)%2=1 by omega]
    simp [e,show (m+1)%2=1 by omega]
  rw [Rig.out,A,c.physical,Int.zero_add,Nat.add_assoc,Ruler.add,c.digit] at v
  change (frame (frame (launch a k) (cadence k*after (b+n) i)) r (c.tap i) ^^ c.bias i)=
    (!((b+n).testBit i ^^ decide (a=0))) at v
  rw [launchPhase] at v
  have d : b≤after (b+n) i := by have := recentTime (b+n) i;unfold after;omega
  have w : cadence k*b+atDate k b n i c=lag k+cadence k*after (b+n) i+r := by
    have p : cadence k*b+cadence k*(after (b+n) i-b)=cadence k*after (b+n) i := by
      rw [←Nat.mul_add,Nat.add_sub_of_le d]
    unfold atDate r;omega
  dsimp only
  change ((!frame (input a k b) (atDate k b n i c) (c.tap i-base k)) ^^ c.bias i)=_
  rw [input,←Ruler.add,w]
  exact (show ∀ x y z : Bool, (x ^^ y)=(!z) → (!x ^^ y)=z by decide) _ _ _ v

theorem live (fa : a<2^k) (i m n : Nat) :
    let c := install fa
    let u := c.again i m n
    let v := c.event i (m+(n+1))
    Rightmost u v 0 ∧ Gate u (c.side i) (c.sense i) ∧
    A u=(!A v) ∧ A (output u (c.side i))=(!A (output v (c.side i))) ∧
    Rig.changeB u (c.side i)=(!Rig.changeB v (c.side i)) := by
  have h : 3≤cadence k := by
    rw [cadence,Nat.pow_add]
    have f := Nat.le_mul_of_pos_right (2^12) (Nat.two_pow_pos (10*k))
    omega
  exact (install fa).feedback h i m n

end Rule30.Two.SignedRelay.Restore.Orbit
