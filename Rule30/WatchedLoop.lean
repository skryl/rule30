import Rule30.WatchedSwitch

/-!
A comparison consumes a freshly toggled bit on every other pass of
the suspended loop. A one-site diagnostic can release the alarm then.
The ordinary execution remains silent without intervention.
-/
namespace Rule30.Watched

theorem Locked.live {w : Nat} (h : Locked w) (n : Nat) : live w n :=
  fun i _ => (h.forever i).stable.2.1

set_option maxRecDepth 3000 in
theorem Locked.change {w : Nat} (h : Locked w) :
    (next (w ^^^ 1)).testBit 0=false ∧
    (next w).testBit 0=(!w.testBit 0) := by
  have t : ∀ z : Fin 256, z.val%16=2 ∨ z.val%16=5 →
      (next (z.val ^^^ 1)).testBit 0=false ∧
      (next z.val).testBit 0=(!z.val.testBit 0) := by decide +kernel
  have a : Match w (w%256) 8 := initial _ _
  have b : Match (w ^^^ 1) (w%256 ^^^ 1) 8 := by
    intro i hi
    rw [Nat.testBit_xor,Nat.testBit_xor,a i hi]
  have u := h.stable.1
  rw [b.next 0 (by decide),a.next 0 (by decide),a 0 (by decide)]
  exact t ⟨w%256,by omega⟩ (by dsimp;omega)

theorem Locked.release {w : Nat} (h : Locked w) :
    (alarm.fires (run (flip (row w) 2) 4) ↔ w.testBit 0=true) := by
  have t : ∀ z : Fin 16, z.val=2 ∨ z.val=5 →
      (mark (z.val ^^^ 1)=true ↔ z.val.testBit 0=true) := by decide +kernel
  have a : Match w (w%16) 4 := initial _ _
  have b : Match (w ^^^ 1) (w%16 ^^^ 1) 4 := by
    intro i hi
    rw [Nat.testBit_xor,Nat.testBit_xor,a i hi]
  rw [show (2:Int)=2+↑(0:Nat) by decide,←bit_flip,compare]
  change mark (w ^^^ 1)=true ↔ _
  rw [b.mark,a 0 (by decide)]
  exact t ⟨w%16,by omega⟩ h.stable.1

theorem reuse {w : Nat} (h : Locked w) (n : Nat) :
    let x := run (row w) (4*n)
    run x 4 2=(!x 2) ∧ run (flip x 2) 4 2=false ∧
      (alarm.fires (run (flip x 2) 4) ↔ x 2=true) := by
  rw [orbit (h.live n)]
  dsimp only
  have g := h.forever n
  have a := g.change
  have sample (u : Nat) : row u 2=u.testBit 0 := read u 0
  refine ⟨?_,?_,?_⟩
  · rw [reset _ g.stable.2.1,sample,sample];exact a.2
  · rw [show (2:Int)=2+↑(0:Nat) by decide,←bit_flip,output]
    have m (u : Nat) : state 0 (pass u) (2+↑(0:Nat))=(next u).testBit 0 :=
      right 0 (pass u) 1
    rw [m]
    exact a.1
  rw [g.release,sample]

/-- The two counterfactuals change exactly the same raw site in
consecutive visits. One releases a report, the other does not. -/
theorem alternation {w : Nat} (h : Locked w) (n : Nat) :
    let x := run (row w) (4*n)
    alarm.fires (run (flip x 2) 4) ↔ ¬ alarm.fires (run (flip (run x 4) 2) 4) := by
  have p := reuse h n
  have q := reuse h (n+1)
  dsimp only at p q ⊢
  rw [Nat.mul_succ,run_add] at q
  rw [p.2.2,q.2.2,p.1]
  simp

end Rule30.Watched
