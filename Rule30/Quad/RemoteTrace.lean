import Rule30.Quad.Remote

/-!
Pack a bounded sequence of stationary sample values into a word.
A valid trace controls the continuously monitored alarm in every
complete interval, including the ticks between samples.
-/
namespace Rule30.Quad.Remote
open Compact (history sampleWord fromSample)

def trace (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => let z := sampleWord a
           (z.testBit 0).toNat ||| (trace (fromSample z) n <<< 1)

theorem shift (a i : Nat) : history a (i+1) = history (Compact.cycle a) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [history,ih];rfl

theorem trace_bit (a n i : Nat) (hi : i<n) : (trace a n).testBit i=bit a i := by
  induction n generalizing i a with
  | zero => omega
  | succ n ih =>
    simp only [trace,Nat.testBit_or,Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      simp only [bit,history,decide_eq_false (show ¬0≥1 by decide),Bool.false_and,Bool.or_false]
      cases (sampleWord a).testBit 0 <;> decide
    | succ i =>
      have q (u : Bool) : u.toNat.testBit (i+1)=false := by
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show u.toNat<2^1 by cases u <;> decide)
          (Nat.pow_le_pow_right (show 0<2 by decide) (by omega)))
      rw [q,Bool.false_or,decide_eq_true (show i+1≥1 by omega),Bool.true_and,
        Nat.add_sub_cancel,ih _ _ (by omega),bit,bit,shift]
      rfl

variable {x : Row} {a : Nat}

theorem State.at_gate (h : State x a) (i : Nat) :
    Station.Ready (run x ((i+1)*272)) Compact.processor (!(bit a i)) ∧
    ∀ j : Nat, j<21 → run x (i*272+(64+10*j)) (-20+↑j)=(!(bit a i)) := by
  obtain ⟨b,z⟩ := (h.future i).ready
  have k := (z.read.symm.trans (Compact.observed z (h.future i).word))
  constructor
  · have q := z.next
    rw [k] at q
    rw [Nat.succ_mul,run_add]
    exact q
  intro j hj
  have r := z.flight j hj
  rw [k] at r
  rw [run_add,show 64+10*j=45+17+(10*j+2) by omega,
    show (-20:Int)+↑j= -↑(21:Nat)+↑j+1 by omega]
  exact r

theorem State.alarm (h : State x a) (n t : Nat) (ht : t<n*272) :
    Compact.alarm.fires (run x t) ↔
      ∃ i<n, t=tick i ∧ (trace a n).testBit i=true := by
  rw [h.report]
  constructor
  · rintro ⟨i,rfl,taken⟩
    have e : i<n := by unfold tick at ht; omega
    exact ⟨i,e,rfl,(trace_bit _ _ _ e).trans taken⟩
  rintro ⟨i,lt,z,k⟩
  exact ⟨i,z,(trace_bit _ _ _ lt).symm.trans k⟩

end Rule30.Quad.Remote
