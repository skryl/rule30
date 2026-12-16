import Rule30.CopperPath

/-! A packet cannot counterfeit a fresh panel. A second packet
could agree on all distant first arrival times only at one
specified delay. The earliest stage at that delay has a different
third bit in the preamble, regardless of its eastern data. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

variable {x : Row} {d e : Int} {T : Nat}

theorem mismatch (h : Pulse x d) : ¬Coupler.Panel (run x 57) (d-41) := by
  intro p
  have w := atStage (T:=57) h.1.west h.ready (Or.inr crossed) (by rw [width];decide)
  let s := stage start crossing 57
  have c : s.bits<2^s.fixed ∧ 2<s.fixed ∧ s.bits.testBit 2≠Coupler.stock.testBit 2 :=
    by decide +kernel
  exact c.2.2 ((forcedBit w c.1 c.2.1).trans (p.2 2 (by decide)).symm)

theorem sameArrival (h : Coupler.Panel x d) (a : x (d+31)=false)
    (g : Coupler.Panel (run x T) e) {n : Nat} (v : e=d-41*↑n) : T=129*n := by
  have u := speed h a g.1 (k:= -↑n) (by omega)
  have h₀ := (h.send a n).1
  rw [←v] at h₀
  have c : hit (run (run x T) (72+129*n-T)) e := by
    rw [←run_add,show T+(72+129*n-T)=72+129*n by omega]
    exact h₀.1
  cases b : run x T (e+31) with
  | true =>
    have l := (g.block b).1 0 (72+129*n-T)
    rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero] at l
    exact False.elim (l c)
  | false =>
    have l := (g.send b 0).1
    rw [Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero] at l
    have m := Nat.le_of_not_gt (fun f => l.2 _ f c)
    have r := l.1
    rw [←run_add] at r
    have s := Nat.le_of_not_gt (fun f => h₀.2 _ f r)
    omega

theorem singlePacket (h : Coupler.Panel x d) (a : x (d+31)=false)
    (g : Coupler.Panel (run x T) e) : T=0 ∧ e=d := by
  obtain ⟨k,v,_⟩ := lined h.1 g.1
  have c := cannotFollow h a g.1
  obtain ⟨n,w⟩ : ∃ n : Nat, e=d-41*↑n := ⟨(-k).toNat,by omega⟩
  have z := sameArrival h a g w
  cases n with
  | zero => exact ⟨z,by omega⟩
  | succ n =>
    apply False.elim
    apply mismatch (h.send a n).2
    rw [←run_add,show 72+129*n+57=T by omega,
      show d-41*↑n-41=e by omega]
    exact g

end Rule30.Copper
