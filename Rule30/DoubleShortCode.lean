import Rule30.DoubleStored

/-!
Joint zero has a shorter time code than the full two-bit report. Six
of the eight samples already exclude every other pattern. The literal
eight-bit code is given separately so either test can be used.
-/
namespace Rule30.Double.Pulse
open Rotor.Front.Pair.Compass.Four (sweep)

/-- Read 11101001, oldest bit first. -/
def joint (a : Nat → Bool) : Bool :=
  decide (∀ i : Fin 8, a i.val=(0b11101001:Nat).testBit i.val)

/-- Read 11?01?01, oldest bit first. -/
def six (a : Nat → Bool) : Bool :=
  a 0 && !a 1 && a 3 && !a 4 && a 6 && a 7

theorem six_eq {a b : Nat → Bool} (e : ∀ i<8, a i=b i) : six a = six b := by
  simp only [six,e 0 (by decide),e 1 (by decide),e 3 (by decide),e 4 (by decide),
    e 6 (by decide),e 7 (by decide)]

theorem decoded_joint {a : Nat → Bool} (h : decode a=3) : joint a=true := by
  unfold decode at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · rename_i e
    rw [agrees,decide_eq_true_eq] at e
    rw [joint,decide_eq_true_eq]
    exact fun i => e ⟨i.val,by omega⟩
  contradiction

theorem joint_six {a : Nat → Bool} (h : joint a=true) : six a=true := by
  rw [joint,decide_eq_true_eq] at h
  rw [six_eq (b:=(0b11101001:Nat).testBit) (fun i hi => h ⟨i,hi⟩)]
  decide

private def early (u : Port) (j : Nat) :=
  if j<28 then (sweep 1 u.code (48-j)).testBit j else false

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem lead_raw : ∀ a : Fin 16, ∀ p q : Bool, ∀ k : Fin 28,
    six (fun i => early ⟨a,p,q⟩ (k.val+i))=false := by decide +kernel

private theorem lead_table (u : Port) (j : Fin 28) :
    six (fun i => early u (j.val+i))=false :=
  lead_raw u.a u.p u.q j

theorem six_before (s : State) (X : Nat → Bool)
    (h : ∀ j, X j=if j<28 then (power (1968-j) s.code).testBit j else false)
    (j : Nat) : six (fun i => X (j+i))=false := by
  by_cases l : j<28
  · let u := (iterateSource State.next s 30).port
    have a (i : Nat) (_ : i<8) : X (j+i)=early u (j+i) := by
      rw [h,early]
      split
      · rw [show 1968-(j+i)=64*30+(48-(j+i)) by omega,power_plus,
          power_sweep,power_sweep,s.steps]
        rfl
      · rfl
    rw [six_eq a]
    exact lead_table u ⟨j,l⟩
  simp [six,h,l]

end Rule30.Double.Pulse
