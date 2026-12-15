import Rule30.ForwardLoomBendPort
import Rule30.HiddenTileRelayPulse
import Rule30.Plan.Packed

/-! A stationary read pushes the literal bit four sites west in
six ticks. The bit returns to its old address four ticks later.
An independent replacement of the western bit fixes the answer. -/
namespace Rule30.ForwardLoom.Bend
open HiddenTile HiddenTile.Cascade Plan.Packed
open HiddenTile.Relay (play)

variable {x : Row} {j : Int} {w p : Nat} {a : Bool}

theorem whole (h : Strip x j w p) (l : p<2^w) (n : Nat) :
    ∃ z : Fin (2^n), Strip x j (w+n) (2^w*z.val+p) := by
  let f := fun i : Nat => x (j+↑w+↑i)
  refine ⟨⟨pack f n,pack_lt _ _⟩,?_⟩
  intro i hi
  rw [Nat.testBit_two_pow_mul_add _ l]
  split
  · exact h _ (by omega)
  rw [pack_bit,decide_eq_true (by omega),Bool.true_and]
  unfold f
  rw [show j+↑w+↑(i-w:Nat)=j+↑i by omega]

theorem evolved (h : Strip x j w p) (t : Nat) :
    Strip (run x t) (j+↑t) (w-2*t) (play p t) := by
  intro i hi
  rw [show j+↑t+↑i=j+↑i+↑t by omega]
  exact HiddenTile.Relay.evolve h t i hi

def frame1 (a : Bool) (z : Nat) := 2^28*z+payload a
def frame2 (a : Bool) := if a then 0x618a else 0x358a
def Next (x : Row) (a : Bool) := Strip x (-14) 15 (frame2 a)

theorem Port.ready (h : Port x a) :
    ∃ z : Fin 128, (a=true → z.val.testBit 0=true) ∧ Strip x (-24) 35 (frame1 a z.val) := by
  have l : payload a<2^28 := by cases a <;> decide
  obtain ⟨u,g⟩ := whole h.1 l 7
  refine ⟨u,?_,g⟩
  intro e
  have v := g 28 (by decide)
  rw [Nat.testBit_two_pow_mul_add _ l,if_neg (by decide)] at v
  exact v.symm.trans (h.2 e)

set_option maxHeartbeats 4000000 in
private theorem test : ∀ a r,∀ z : Fin 128,(a=true → z.val.testBit 0=true) →
    let p := change (frame1 a z.val) 24 r
    (play p 6).testBit 14=r ∧ (play p 10)%2^15=frame2 r := by decide +kernel

theorem Port.transfer (h : Port x a) (r : Bool) :
    run (set x 0 r) 6 (-4)=r ∧ Next (run (set x 0 r) 10) r := by
  obtain ⟨z,ok,u⟩ := h.ready
  have e := edit u 24 r
  rw [show (-24:Int)+↑(24:Nat)=0 by decide] at e
  have t := test a r z ok
  exact ⟨(evolved e 6 14 (by decide)).trans t.1,
    (evolved e 10).trim (by decide) t.2⟩

theorem Next.bits (h : Next x a) : x 0=a ∧ x (-4)=(!a) := by
  have v := h 14 (by decide)
  have w := h 10 (by decide)
  cases a <;> exact ⟨v,w⟩

private theorem again : ∀ a r,∀ z : Fin 64,
    let p := change (2^15*z.val+frame2 a) 10 r
    (play p 6).testBit 0=r ∧ (play p 10).testBit 0=r := by decide +kernel

theorem Next.transfer (h : Next x a) (r : Bool) :
    run (set x (-4) r) 6 (-8)=r ∧ run (set x (-4) r) 10 (-4)=r := by
  obtain ⟨z,u⟩ := whole h (by cases a <;> decide) 6
  have e := edit u 10 r
  rw [show (-14:Int)+↑(10:Nat)= -4 by decide] at e
  have t := again a r z
  exact ⟨(evolved e 6 0 (by decide)).trans t.1,(evolved e 10 0 (by decide)).trans t.2⟩

end Rule30.ForwardLoom.Bend
