import Rule30.CopperResidue

/-! A common choice of far-west phase never prevents a sufficiently
late true or false upper reading. Only one of the recurring readings
can have a complete sender in any single realization. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)
open Queue (Panel launch)

variable (p : Program) (j k : Nat) (u : Word)

def Reads (D : Nat) (b : Bool) :=
  let q := Queue.panel p
  q.after (q.deck j (b::u)) D (q.tap k)=(!b)

theorem phasedDelay (h : j<k) (A : Nat) (s : Int) :
    ∃ D, A≤D ∧ D<A+533*2^(k+1) ∧ label p k D=s%533 ∧ ∀ b, Reads p j k u D b := by
  obtain ⟨w,l,a⟩ := choose (Queue.panel p) j k A u h
  obtain ⟨n,f,g⟩ := resolve p k (A+w) s
  have v := Nat.mul_le_mul_left (2^(k+1)) (show n≤532 by omega)
  refine ⟨A+w+2^(k+1)*n,by omega,by omega,g,fun b => ?_⟩
  unfold Reads
  dsimp only
  rw [Queue.Panel.deck,Nat.pow_succ,Nat.mul_assoc,again,
    show (2*n)%2=0 by omega,show decide (0=1)=false by decide,Bool.xor_false]
  exact a b

theorem readyAt {D : Nat} {b : Bool} (f : Reads p j k u D b) :
    Contact p j k u D b := by
  let q := Queue.panel p
  let x := trialRow p j k u D b
  let d := arrival p k D
  have r := retained p j k u D b
  have g := board p j k u D b
  have v : run x (raw p D) (d+31)=(!b) := by
    rw [show d+31=q.tap k+↑(raw p D) by unfold d arrival port q;omega]
    exact (r (raw p D) _ (Int.le_refl _)).trans f
  refine ⟨⟨rfl,rfl⟩,r,g,v,fun n e => ?_⟩
  exact (inTime g (clean g.1 e)).trans (by rw [v];simp)

theorem renewed {D : Nat} {b : Bool} (f : Reads p j k u D b) (n : Nat) :
    let x := trialRow p j k u D b
    let U := D+2^k*(533*n)
    label p k U=label p k D ∧
    run x (raw p U) (arrival p k U+31)=((!b) ^^ decide (n%2=1)) ∧
    (Coupler.Panel (run x (raw p U)) (arrival p k U) ↔ n=0) := by
  let x := trialRow p j k u D b
  let U := D+2^k*(533*n)
  let q := Queue.panel p
  refine ⟨revisit p k D n,?_,?_⟩
  · rw [show arrival p k U+31=q.tap k+↑(raw p U) by unfold arrival port q;omega]
    have z := again q (launch j (b::u)) k D (533*n)
    rw [show (533*n)%2=n%2 by omega,←Queue.Panel.deck,f] at z
    exact ((retained p j k u D b) (raw p U) _ (Int.le_refl _)).trans z
  constructor
  · intro a
    have v := (uniquePanel (board p j k u D b) a).1
    by_cases n₀ : n=0
    · exact n₀
    have r := Nat.mul_pos (Nat.two_pow_pos k) (show 0<533*n by omega)
    obtain ⟨m,t⟩ := power p 0
    rw [Nat.pow_zero,Nat.mul_one] at t
    unfold raw at v
    rw [t] at v
    exact False.elim ((Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (show D<U by unfold U;omega)
      (Nat.two_pow_pos m))) v)
  intro a
  rw [a,Nat.mul_zero,Nat.add_zero]
  exact board p j k u D b

end Rule30.Copper
