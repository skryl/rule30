import Rule30.TrackChimeDividerDelay

/-! A fixed chain of divide-by-eight stages serves each appendant.
The empty command consumes no token but divides by eight once,
starting at its first input pulse. -/
namespace Rule30.TrackChime.Divider
open HiddenTile.Ivy.Fifo (Word line cursor)
set_option Elab.async false
set_option maxHeartbeats 400000

def stages : Word → Wire → Wire
  | [],f => f
  | b::v,f => stages v (choose f 8 (if b then 3 else 2))

theorem chain (a : Word) {f : Wire} {n q : Nat} (h : Train f n q) :
    Train (stages a f) (n+Drum.value a*q) (8^a.length*q) := by
  induction a generalizing f n q with
  | nil => simpa [stages,Drum.value,Rotor.Front.Pair.Compass.Queue.body] using h
  | cons b a ih =>
    have k : (if b then 3 else 2)<8 := by cases b <;> decide
    have y := ih (h.filter k)
    rw [stages,Drum.cons,List.length_cons,Nat.pow_succ,Nat.mul_assoc,Nat.add_mul,
      Nat.mul_assoc 8,Nat.mul_left_comm 8 (Drum.value a),←Nat.add_assoc]
    exact y

def filter (a : Word) : Option Bool → Wire → Wire
  | none,f => choose f 8 0
  | some b,f => if b then stages a f else f

def multiplier (a : Word) (b : Option Bool) := 8^(Drum.send a b).length
def delayBits (a : Word) (b : Option Bool) := Drum.value (Sieve.append a b)

theorem selected (a : Word) (b : Option Bool) {f : Wire} {n q : Nat} (h : Train f n q) :
    Train (filter a b f) (n+delayBits a b*q) (multiplier a b*q) := by
  cases b with
  | none =>
    simpa [filter,multiplier,delayBits,Sieve.append,Drum.value,Drum.send,
      Rotor.Front.Pair.Compass.Queue.body] using h.filter (show 0<8 by decide)
  | some b =>
    cases b
    · simpa [filter,multiplier,delayBits,Sieve.append,Drum.value,Drum.send,
        Rotor.Front.Pair.Compass.Queue.body] using h
    exact chain _ h

theorem multiple (q : Nat) (a u : Word) :
    q*2^Ray.depth u.head? ∣ delayBits a u.head?*Drum.tail q u ∧
    q*2^Ray.depth u.head? ∣ multiplier a u.head?*Drum.tail q u := by
  cases u with
  | nil =>
    simp only [List.head?_nil,Ray.depth,delayBits,multiplier,Sieve.append,Drum.send,
      Drum.tail,Drum.value,Rotor.Front.Pair.Compass.Queue.body,List.length_nil,List.length_cons,
      Nat.pow_zero,Nat.one_mul,Nat.zero_div,Nat.zero_mul]
    exact ⟨Nat.dvd_zero _,2,by omega⟩
  | cons b w =>
    have z : q*2^Ray.depth (b::w).head? ∣ Drum.tail q (b::w) := by
      rw [Drum.tail,List.length_cons,Nat.pow_succ,Nat.mul_right_comm]
      cases b
      · exact ⟨8^w.length*4,by
          change 8^w.length*q*8=q*2*(8^w.length*4)
          rw [Nat.mul_comm (8^w.length) q,Nat.mul_assoc,Nat.mul_assoc q,
            Nat.mul_left_comm 2]
        ⟩
      rw [Nat.mul_right_comm]
      simpa [Ray.depth] using Nat.dvd_mul_left q (8^w.length*8)
    exact ⟨Nat.dvd_mul_left_of_dvd z _,Nat.dvd_mul_left_of_dvd z _⟩

theorem accounting (q : Nat) (a u : Word) :
    delayBits a u.head?*Drum.tail q u+Sieve.count u.head?*(q*2^Ray.depth u.head?)=
    18*q+(Drum.work u.head?+1)*q+Drum.value (Drum.send a u.head?)*Drum.tail q u := by
  rw [Sieve.pulses]
  cases u with
  | nil =>
    simp [delayBits,Sieve.append,Drum.send,Drum.value,Drum.tail,
      Rotor.Front.Pair.Compass.Queue.body,Bool.toNat]
  | cons b w => cases b <;> simp [delayBits,Sieve.append,Drum.send] <;> omega

end Rule30.TrackChime.Divider
