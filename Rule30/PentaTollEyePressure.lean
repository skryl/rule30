import Rule30.PentaTollEyePair

/-! The same fixed universal background and the specific CM2
input [incX, incY, decY 0], both counters initially zero.
The queue hypothesis rules out a periodic return or any
finite bound on delivery delay for this one instance. -/
namespace Rule30.Penta.Toll.Eye
open Station (machine)
set_option Elab.async false

theorem active : ¬Two.CM.Terminates growing (stage 0) := by
  rw [←Two.CM.partialRun]
  rintro ⟨n,h⟩
  have a (v : Nat) (k : Nat) :
      ¬Two.CM.finished growing (iterateSource (Two.CM.next growing) (stage v) k) := by
    induction k using Nat.strongRecOn generalizing v with
    | ind k ih =>
      match k with
      | 0 => change ¬3≤0;decide
      | 1 => change ¬3≤1;decide
      | 2 => change ¬3≤2;decide
      | k+3 => exact ih k (by omega) (v+1)
  exact a 0 n h

theorem pressure (x : Row) (h : accepts x) (g : FIFO growing (stage 0) x) :
    let u := machine growing (stage 0)
    (∀t,¬plate.fires (run x t)) ∧
    Changing x (-1) ∧ Changing x 4 ∧ Changing x 220 ∧
    (∀i : Int,-1≤i → Changing x i ∨ Changing x (i+1)) ∧
    (∀k,∃j,k≤j ∧ k<backlog u x j) ∧
    (∀t d,∃j,t≤j ∧ (received u x 0 (j+d)).length <
      (Triad.beginAt u.s ++ sentOut u x 0 (u.D*j)).length) := by
  have e := initial growing (stage 0) x h
  have o := (order_iff growing (stage 0) x).mpr g
  obtain ⟨a,b,c⟩ := o.changing e interpreterGrows
  have l := (universalOrder growing (stage 0) x h g).2.1
  exact ⟨fun t f => active (l.mp ⟨t,f⟩),a,b,c,fun _ p => a.pair p,
    o.unbounded e interpreterGrows,o.lag e interpreterGrows⟩

end Rule30.Penta.Toll.Eye
