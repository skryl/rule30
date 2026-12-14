import Rule30.SensorWitness

/-!
A finite trace verifier with no fixed horizon. The exact equivalence
checks the entire right word from one initial row. Existence of
witnesses for every horizon is a separate question.
-/
namespace Rule30.Sensor.Plan

open ReturnMemory

def verify (a : Bool) (s v : Nat) : Nat → Bool
  | 0 => true
  | d+1 => (test (s%128) == v.testBit 0) && verify a (update a s) (v >>> 1) d

def packed (w : Nat) := (w <<< 4) ||| 5

def row (a : Bool) (w : Nat) := seed a (payload w (w.log2+1))

theorem exact {a b : Bool} {x : Row} {w : Nat}
    (h : Ready x a b) (p : Packed x 1 w) (v d : Nat) :
    verify a w v d=true ↔ ∀ n<d, reading x n=v.testBit n := by
  induction d generalizing x w b v with
  | zero =>
    rw [verify];simp
  | succ d ih =>
    have z := ih (w:=update a w) h.next ((h.prepend p).play 373) (v >>> 1)
    rw [verify,Bool.and_eq_true,beq_iff_eq,z,←(show reading x 0=test (w%128) from h.evaluate p 0)]
    have step (m : Nat) : reading (run x 373) m=reading x (m+1) := by
      rw [reading,epoch,←run_add,show 373+373*m=373*(m+1) by omega];rfl
    constructor
    · rintro ⟨first,rest⟩ n hn
      cases n with
      | zero => exact first
      | succ m =>
        have e := rest m (by omega)
        rw [step,Nat.testBit_shiftRight,show 1+m=m+1 by omega] at e
        exact e
    intro u
    refine ⟨u 0 (by omega),?_⟩
    intro n hn
    rw [step,Nat.testBit_shiftRight,show 1+n=n+1 by omega,u _ (by omega)]

theorem samples (a : Bool) (w v d : Nat) :
    verify a (packed w) v d=true ↔ ∀ n<d, reading (row a w) n=v.testBit n :=
  exact (prepared _ _) (loaded a w _ Nat.lt_log2_self) _ _

theorem reports {a : Bool} {w v d : Nat} (h : verify a (packed w) v d=true)
    (t : Nat) (ht : t<373*d) :
    (alarm a).fires (run (row a w) t) ↔ ∃ n, t=373*n+6 ∧ v.testBit n=true := by
  have e : Ready (row a w) a false := prepared _ _
  rw [e.reports]
  exact exists_congr fun n => and_congr_right fun p => by rw [(samples _ _ _ _).mp h n (by omega)]

theorem first {a : Bool} {w n : Nat} (h : verify a (packed w) (2^n) (n+1)=true)
    (t : Nat) (ht : t≤373*n+6) :
    (alarm a).fires (run (row a w) t) ↔ t=373*n+6 := by
  rw [reports h _ (by omega)]
  constructor
  · rintro ⟨k,p,q⟩
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at q;omega
  intro p
  exact ⟨n,p,by simp [Nat.testBit_two_pow]⟩

theorem branch {a : Bool} {w n v : Nat} (h : verify a (packed w) v n=true)
    (k : Nat) (hk : k<n) :
    let z := run (row a w) (373*k+36)
    (In z (-19) true ↔ v.testBit k=true) ∧
    (Out z (-11) false ↔ v.testBit k=false) := by
  have e : Ready (row a w) a false := prepared _ _
  rw [←(samples _ _ _ _).mp h k hk]
  exact ⟨(e.paths k).1,(e.paths k).2.1⟩

end Rule30.Sensor.Plan
