import Rule30.ForwardLoomMedianSimulation

/-! The actual contact dates, including the genuine late lows,
are pairwise distinct at fixed length. -/
namespace Rule30.ForwardLoom.Median
open Sieve (Bits)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (comparison)

variable {d : Nat} {u v x y : Bits} (h : Fits d u v) (g : Fits d x y)

include h in
theorem inside : launch 0 (raw d u v)<gap d := by
  have a := (Rotor.Front.Pair.Compass.Queue.range 0 (raw d u v)).2
  rw [Rotor.Front.Pair.Compass.Queue.limit,length h,Nat.zero_add] at a
  have e := Nat.pow_le_pow_right (show 0<2 by decide) (show 3*size d≤address d+1 by
    have := limit d;omega)
  have := Nat.two_pow_pos (address d+1)
  unfold gap;omega

include h g in
theorem unique {b c : Bool} :
    time d u v b=time d x y c ↔ b=c ∧ u=x ∧ v=y := by
  constructor
  · intro e
    have p : 0<Toll.period := period ▸ (Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path.seed program).positive
    have f := Nat.eq_of_mul_eq_mul_left p e
    have l := arrival h b
    have r := arrival g c
    have a := inside h
    have z := inside g
    have q := difference d
    have k : b=c := by cases b <;> cases c <;> first | rfl | omega
    subst c
    have j : launch 0 (raw d u v)=launch 0 (raw d x y) := by omega
    have m := (comparison 0 (raw d u v) (raw d x y)).mp (by rw [j])
    have i := fields h
    rw [m,(fields g).1,(fields g).2] at i
    exact ⟨rfl,i.1.symm,i.2.symm⟩
  rintro ⟨rfl,rfl,rfl⟩
  rfl

include h g in
theorem distinct :
    stamp (raw d u v) (index d)=stamp (raw d x y) (index d) ↔ u=x ∧ v=y := by
  rw [stamp,stamp,(real h).2,(real g).2]
  exact (unique h g).trans ⟨And.right,by rintro ⟨rfl,rfl⟩;exact ⟨rfl,rfl,rfl⟩⟩

def writes (c : State) := c.tape.head?=some true ∧ program.rules c.phase≠[]

theorem shrink {c : State} (l : ¬CTS.halted c) (z : ¬writes c) :
    (CTS.next c).tape.length+1=c.tape.length := by
  rcases c with ⟨q,_|⟨b,w⟩⟩
  · exact False.elim (l rfl)
  cases b
  · rfl
  have e : program.rules q=[] := Classical.byContradiction fun h => z ⟨rfl,h⟩
  change (w++program.rules q).length+1=w.length+1
  rw [e,List.append_nil]

theorem Safe.recurs {c : State} (h : Safe c) (k : Nat) : ∃ i≥k,writes (At c i) := by
  apply Classical.byContradiction
  intro f
  have a (i : Nat) : (At c (k+i)).tape.length+i=(At c k).tape.length := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have z := shrink (h (k+i)).2 fun u => f ⟨_,by omega,u⟩
      rw [←Nat.add_assoc k i 1,plus c (k+i) 1,show ∀ y,At y 1=CTS.next y from fun _ => rfl]
      omega
  have e := a ((At c k).tape.length+1)
  omega

end Rule30.ForwardLoom.Median
