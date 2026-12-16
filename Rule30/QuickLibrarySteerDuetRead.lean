import Rule30.QuickLibrarySteerDuetFront

namespace Rule30.Quick.Seven.Library.Steer.Duet
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000

/-! The discriminator has three outputs at every ordinary
tick. The first nonblank output returns the symbol itself. -/

set_option maxHeartbeats 38000000 in
theorem symbols : ∀s : Bool,∀i : Fin (distance s),
    let t := date s i.val
    let k := prefixLen s t
    0<extra s t ∧ extra s t≤7 ∧
      (ideal s t).testBit k≠base (-137-↑(lower s+i.val:Nat)-25*↑t) ∧
      ∀u : Fin 256,(∀a : Fin (extra s t+1),u.val.testBit a.val=
        (ideal s t).testBit (k-1+a.val)) → signatures.contains u.val=s := by
  decide +kernel

variable {x : Row} {j : Int} {s : Bool} {t : Nat}

theorem Send.signal (h : Send x j s) (i : Fin (distance s))
    (e : j=↑(lower s+i.val:Nat)) : read (run x (date s i.val))=some s := by
  let t := date s i.val
  have l : t<period s := (arrivalTable s i).1
  have a : reach s t=lower s+i.val := (arrivalTable s i).2.1
  obtain ⟨p,u,v,b⟩ := symbols s i
  have w : 0<prefixLen s t := (frontTable s ⟨t,l⟩).2.1
  have z : j-↑(2*period s:Nat)+↑t+↑(prefixLen s t)=0 := by unfold prefixLen at *;omega
  change read (run x t)=some s
  change 0<extra s t at p
  change extra s t≤7 at u
  rw [read,if_neg]
  · congr 1
    apply b ⟨probe (run x t),pack_lt _ _⟩
    intro m
    have o : m.val<extra s t+1 := m.isLt
    change (probe (run x t)).testBit m.val=(ideal s t).testBit (prefixLen s t-1+m.val)
    rw [probe,pack_bit,decide_eq_true (by omega : m.val<8),Bool.true_and,
      h.trace _ l _ (by unfold amount;omega)]
    congr 1;omega
  have y := h.trace _ l (prefixLen s t) (by unfold amount;omega)
  rw [z] at y
  rw [h.protect l _ (by omega),←y,wall,show -137-(j+25*↑t)= -137-↑(lower s+i.val:Nat)-25*↑t by omega]
  exact Ne.symm v

def First (x : Row) (s : Bool) (t : Nat) :=
  read (run x t)=some s ∧ ∀k<t,read (run x k)=none

theorem Send.single (h : Send x j s) (i : Fin (distance s))
    (e : j=↑(lower s+i.val:Nat)) : First x s (date s i.val) := by
  refine ⟨h.signal i e,?_⟩
  intro k u
  have l := Nat.lt_trans u (arrivalTable s i).1
  have z : reach s k<lower s+i.val := (arrivalTable s i).2.2 ⟨k,l⟩ u
  exact h.quiet l (by omega)

theorem Send.first (h : Send x j s) (i : Fin (distance s)) (n : Nat)
    (e : j=↑(lower s+i.val+distance s*n:Nat)) :
    First x s (period s*n+date s i.val) := by
  induction n generalizing x j with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add]
    exact h.single i (by omega)
  | succ n ih =>
    rw [Nat.mul_succ] at e
    have g := ih h.next (by omega)
    rw [Nat.mul_succ,show period s*n+period s+date s i.val=
      period s+(period s*n+date s i.val) by omega]
    refine ⟨by rw [run_add];exact g.1,?_⟩
    intro k u
    by_cases z : k<period s
    · exact h.waiting z (by omega)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : period s≤k)
    rw [run_add]
    exact g.2 _ (by omega)

end Rule30.Quick.Seven.Library.Steer.Duet
