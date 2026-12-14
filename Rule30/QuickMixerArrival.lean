import Rule30.QuickMixerCode

/-!
A certificate for the first sample that sets the autonomous alarm.
The certificate is checked by ordinary natural number reductions.
-/
namespace Rule30.Quick.Seven.Mixer
open Decade (Rail packed)
open Lifetime (InBox)

def cycle (x : Nat) := carry .emit (carry .sample x)
def state (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => cycle (state x k)

def check (x : Nat) : Nat → Bool
  | 0 => sense .sample x
  | k+1 => !(sense .sample x) && check (cycle x) k

private theorem move (x n : Nat) : state x (n+1)=state (cycle x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cycle (state x (n+1))=cycle (state (cycle x) n)
    rw [ih]

theorem checked {x k : Nat} (h : check x k=true) (i : Nat) (l : i≤k) :
    sense .sample (state x i)=decide (i=k) := by
  induction k generalizing x i with
  | zero =>
    rw [show i=0 by omega]
    exact h
  | succ k ih =>
    rw [check,Bool.and_eq_true,Bool.not_eq_true'] at h
    cases i with
    | zero => simpa [state] using h.1
    | succ i =>
      rw [move,ih h.2 _ (by omega)]
      simp

variable {r : Nat → Rail} (h : Wired watch r) {x : Nat}
  (g : InBox x (Sampler.rear false 0))

include h g in
theorem reach (k : Nat) :
    let z := setUp (r 0) x
    let y := state (Sampler.resume x) k
    (∃ v, Good v y) ∧ run z (30+108*k)=packed (r (2*k)) y := by
  induction k with
  | zero => exact ⟨⟨_,(prep g).2.1⟩,(start _ g).2.1⟩
  | succ k ih =>
    obtain ⟨⟨v,a⟩,e⟩ := ih
    let y := state (Sampler.resume x) k
    have q := sample a
    have m := emit q.next
    have p : run (packed (r (2*k)) y) 54=packed (r (2*k+1)) (carry .sample y) := by
      rw [h (2*k),even]
      exact q.legal.final _
    have b : run (packed (r (2*k+1)) (carry .sample y)) 54=
        packed (r (2*k+1+1)) (cycle y) := by
      rw [h (2*k+1),odd]
      exact m.legal.final _
    refine ⟨⟨_,m.next⟩,?_⟩
    dsimp only
    rw [show 30+108*(k+1)=30+108*k+54+54 by omega,run_add,run_add,e,p,b,
      show 2*(k+1)=2*k+1+1 by omega]
    rfl

include h g in
theorem seen (k : Nat) :
    input (setUp (r 0) x) k=sense .sample (state (Sampler.resume x) k) := by
  obtain ⟨⟨v,a⟩,e⟩ := reach h g k
  rw [input,show 49+108*k=30+108*k+19 by omega,run_add,e,h (2*k),even]
  change run (Decade.start (r (2*k+1)) Op.sample.schedule 54 _) 19 10=_
  rw [(sample a).legal.run _ _ (by decide)]
  rfl

include h g in
theorem arrival {k : Nat} (q : check (Sampler.resume x) k=true) (t : Nat) :
    (mark false).fires (run (setUp (r 0) x) t) ↔ ∃ i, k≤i ∧ t=101+108*i := by
  have v : flag (setUp (r 0) x) 0=false := (start _ g).2.2.1
  apply (execute h g).first v (k:=k)
  · rw [seen h g,checked q _ (by omega)];simp
  intro j l
  rw [seen h g,checked q _ (by omega)]
  simp [show j≠k by omega]

end Rule30.Quick.Seven.Mixer
