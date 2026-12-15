import Rule30.QuickStopCadenceTime

/-! Finite orbit certificates check the original row, ordinary
Rule 30 transitions, literal head bits, and the required termination
or entry into a recurrent regime. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence

open Triplet (Cfg Word)

def rawHead (c : Cfg) (z : Nat) :=
  if phase c then (forward z 8).testBit 29 else (forward z 3).testBit 30

-- The transient length is an upper bound. Early termination is
-- allowed. A live base case must match the certified neutral set.
def terminal (c : Cfg) (z : Nat) (idx : Fin 28) :=
  let b := sample z==79
  decide (sample z=42 ∨ sample z=79) &&
    decide (c.tape=codeword (phase c) b) &&
    decide (z%2^35=(state false).get idx.val)

def trace (idx : Fin 28) : Nat → Cfg → Nat → Bool
  | 0,c,z => decide (z%2^20=0xa5a8e) &&
      if c.tape=[] then decide (choose (sample z)=2) else terminal c z idx
  | n+1,c,z => decide (z%2^20=0xa5a8e) &&
      (if c.tape=[] then decide (choose (sample z)=2) else
      decide (choose (sample z)=0) && decide (choose (sample (advance z))=0) &&
      Triplet.check z && Triplet.check (advance z) &&
      decide (rawHead c z=c.tape.headD false) &&
      trace idx n (CTS.next c) (advance (advance z)))

variable {c : Cfg} {z n : Nat} {i : Fin 28}

theorem sampled (a : Primed (seedRow z)) (c : Cfg) :
    head (port c (seedRow z))=rawHead c z := by
  rw [head,pace a,rawHead,port]
  cases phase c
  · exact forward_pin a (east _ _) 3 (by decide) 30 (by decide)
  exact forward_pin a (east _ _) 8 (by decide) 29 (by decide)

theorem base (a : Primed (seedRow z)) (q : terminal c z i=true) :
    Rel n c (seedRow z) := by
  simp only [terminal,Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨⟨u,w⟩,g⟩ := q
  have eq : c=cyclicState (phase c) (sample z==79) := by
    cases c with
    | mk f t =>
      change t=codeword _ _ at w
      have b : f.val<2 := f.isLt
      cases f with
      | mk v l =>
        change v<2 at b
        rcases show v=0 ∨ v=1 by omega with rfl|rfl
        · exact congrArg (CTS.Config.mk _) w
        exact congrArg (CTS.Config.mk _) w
  rw [eq]
  refine .loop _ ⟨a.neutral (east _ _) (i:=i) g,?_⟩
  rw [(east _ 27).read (by decide)]
  rcases u with u|u <;> rw [u] <;> decide

theorem sound (q : trace i n c z=true) : Rel n c (seedRow z) := by
  induction n generalizing c z with
  | zero =>
    rw [trace,Bool.and_eq_true,decide_eq_true_eq] at q
    have a := Port.init q.1
    obtain ⟨_,q⟩ := q
    split at q
    next h =>
      exact .done h a (by rw [delay,(east _ 27).read (by decide)];exact of_decide_eq_true q)
    next => exact base a q
  | succ n ih =>
    rw [trace,Bool.and_eq_true,decide_eq_true_eq] at q
    have a := Port.init q.1
    obtain ⟨_,q⟩ := q
    split at q
    next h =>
      exact .done h a (by rw [delay,(east _ 27).read (by decide)];exact of_decide_eq_true q)
    next h =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at q
      obtain ⟨⟨⟨⟨⟨u,v⟩,g⟩,f⟩,r⟩,q⟩ := q
      refine .action h a ?_ ?_ ((sampled a c).trans r) ?_
      · rw [delay,(east _ 27).read (by decide)]
        exact u
      · rw [Triplet.replay g,delay,(east _ 27).read (by decide)]
        exact v
      rw [show 22=11+11 by decide,run_add,Triplet.replay g,Triplet.replay f]
      exact ih q

end Rule30.Quick.Stop.Free.Port.Cadence
