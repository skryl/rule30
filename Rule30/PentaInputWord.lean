import Rule30.PentaInputCone

/-! The observable is the actual nine-bit column beginning at t,
independent of the dynamics away from the protected region. -/
namespace Rule30.Penta.Slant.Difference.Input
set_option Elab.async false

def word (r : Film) (t : Nat) :=
  ∀ k : Fin 9, r (t+k.val) (-7)=decide (k.val<7)
def alarm (r : Film) := ∃ t,word r t
def firstEnd (r : Film) (d : Nat) :=
  8≤d ∧ word r (d-8) ∧ ∀ t,word r t → d≤t+8

variable {r : Film} {s m t : Nat}

theorem off (h : ∀u<t+9,r u (-7)=beat u) : ¬word r t := by
  intro b
  apply forbidden ⟨t%442,by omega⟩
  intro j
  rw [←b j,h _ (by omega),modBeat,modBeat (t+j.val)]
  rw [show (t%442+j.val)%442=(t+j.val)%442 by omega]

theorem normal (h : ∀t,r t (-7)=beat t) : ¬alarm r := by
  rintro ⟨t,e⟩
  exact off (fun u _ => h u) e

theorem Sent.breaks (h : Sent r s m) : r (date s m) (-7)≠beat (date s m) := by
  rw [h.endBit,modBeat,h.aligned.endPhase]
  decide +kernel

theorem Sent.first (h : Sent r s m) : firstEnd r (date s m) := by
  have l : 8≤date s m := by unfold date;omega
  refine ⟨l,?_,?_⟩
  · intro j
    by_cases z : j.val=8
    · rw [z,Nat.sub_add_cancel l,h.endBit];rfl
    have d := h.aligned.endPhase
    rw [h.same (by omega),modBeat,show (date s m-8+j.val)%442=332+j.val by omega]
    exact expected ⟨j.val,by omega⟩
  intro t z
  exact Nat.le_of_not_lt (fun a => off (fun u b => h.same (by omega)) z)

theorem Sent.alarm (h : Sent r s m) : alarm r := ⟨_,h.first.2.1⟩

theorem physical {x : Row} (h : Sent (run x) s m) :
    firstBurst x (date s m-8) ∧
    (∀t<date s m,run x t (-7)=beat t) ∧ run x (date s m) (-7)≠beat (date s m) := by
  exact ⟨⟨h.first.2.1,fun u b => by have := h.first.2.2 u b;omega⟩,fun _ a => h.same a,h.breaks⟩

end Rule30.Penta.Slant.Difference.Input
