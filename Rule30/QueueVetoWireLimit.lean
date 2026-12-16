import Rule30.QueueVetoWireMount

/-! Apply the wall constraints to actual generated payloads.
Only three free bits can be replaced by variable phase, nine
by variable phase and placement together. -/
namespace Rule30.QueueVeto.Wire
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)

def choice (n j : Nat) := List.ofFn fun i : Fin n => j.testBit i.val

theorem choices (n : Nat) : Distinct (choice n) (2^n) := by
  intro i j l h e
  apply Nat.ne_of_lt l
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases q : k<n
  · have a := congrArg (fun w : Word => w[k]?) e
    simpa [choice,q] using a
  have a := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega : n≤k))
  rw [Nat.testBit_lt_two_pow a,Nat.testBit_lt_two_pow (Nat.lt_trans l a)]

theorem family (n : Nat) :
    Separates (clock n) (fun i => output (choice n i)) (2^n) (2*n+1) := by
  apply binaryFamily (p:=[]) (k:=2*n) (m:=2) (choices n)
  · intro i _
    have h := parsed (choice n i)
    simpa only [choice,List.nil_append,List.length_ofFn] using h
  intro i _
  rw [List.nil_append,choice,List.length_ofFn,Queue.Binary.capacity,
    show (clock n).E=2^(2*n) from rfl,Nat.log2_two_pow]
  omega

variable (n f : Nat)

theorem moving (d : Nat → Int) (s : Nat → Nat)
    (l : ∀ i<2^n,(clock n).tap (2*n+1+f)≤d i)
    (a : ∀ i<2^n, Lower (output (choice n i)) (d i) (s i)) : n≤f+9 := by
  have h := (family n).moving f d s l a
  apply Nat.le_of_not_gt
  intro g
  have e : 2^(f+10)≤2^n := Nat.pow_le_pow_right (by decide) g
  rw [Nat.pow_add] at e
  have p := Nat.two_pow_pos f
  omega

theorem station (d : Int) (s : Nat → Nat)
    (l : (clock n).tap (2*n+1+f)≤d)
    (a : ∀ i<2^n, Lower (output (choice n i)) d (s i)) : n≤f+3 := by
  have h := (family n).station f d s l a
  apply Nat.le_of_not_gt
  intro g
  have e : 2^(f+4)≤2^n := Nat.pow_le_pow_right (by decide) g
  rw [Nat.pow_add] at e
  have p := Nat.two_pow_pos f
  omega

theorem fixed (d : Int) (s : Nat)
    (l : (clock n).tap (2*n+1+f)≤d)
    (a : ∀ i<2^n, Lower (output (choice n i)) d s) : n≤f := by
  have q := (family n).bound f 1 (fun _ => 0) (by intro _;exact Nat.zero_lt_one)
  have z : 2^n≤2^f*1 := by
    apply q
    intro i j hi hj _ k g
    have v : (clock n).tap k≤(clock n).tap (2*n+1+f) := by
      rcases Nat.eq_or_lt_of_le g with rfl|u
      · exact Int.le_refl _
      exact Int.le_of_lt ((clock n).decreasing u)
    let r := (d-(clock n).tap k).toNat
    have b : (clock n).tap k=d-↑r := by unfold r;omega
    rw [b,a i hi,a j hj]
  apply Nat.le_of_not_gt
  intro g
  have e : 2^(f+1)≤2^n := Nat.pow_le_pow_right (by decide) g
  rw [Nat.pow_succ] at e
  have p := Nat.two_pow_pos f
  omega

theorem noPair (b z : Bool) (w : Word) :
    let c := clock (w.length+2)
    let d := c.tap (2*(w.length+2)+1)-31
    ¬(Coupler.Panel (output (b::z::w)) d ∧ Coupler.Panel (output (b::(!z)::w)) d) := by
  dsimp only
  rintro ⟨h,g⟩
  have a := parsed (b::z::w)
  have v := parsed (b::(!z)::w)
  simp only [List.length_cons] at a v
  have l : w.length+2≤Queue.Binary.capacity (clock (w.length+2)) 2 (2*(w.length+2)) := by
    rw [Queue.Binary.capacity]
    omega
  have t := singleBinary h g a v (by simp only [List.length_cons];exact l)
    (by simp only [List.length_cons];exact l)
  have e := (List.cons.inj t).1
  exact (show ∀ q : Bool, q≠(!q) by decide) z e

end Rule30.QueueVeto.Wire
