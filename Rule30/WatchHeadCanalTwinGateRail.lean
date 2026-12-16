import Rule30.WatchHeadCanalTwinGateRailTable

/-! This longer packet is closed under the same 129-tick transport.
Its three samples at offset −21 are always 010. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Rail
open Packet Plan.Packed
set_option Elab.async false

def Carry (x : Row) (b : Int) := Lower x b 11 ∧ Has x (b+1) 72 wide

variable {x : Row} {b : Int} {t : Nat}

theorem Carry.pulse (h : Carry x b) : Pulse x b :=
  ⟨h.1,h.2.replace (by decide) (by decide +kernel)⟩

theorem Carry.initial (h : Carry x b) : (stage 0).holds x (b-41) := by
  have a : ∀i : Fin 41,(0xb43a3761b3:Nat).testBit i.val=ground 11 (40-i.val) :=
    by decide +kernel
  have l : Has x (b-41+1) 41 0xb43a3761b3 := by
    intro i hi
    rw [show b-41+1+↑i=b-↑(40-i:Nat) by omega,h.1]
    exact a ⟨i,hi⟩
  have u := h.2
  rw [show b+1=b-41+1+↑(41:Nat) by omega] at u
  exact ⟨23,by decide +kernel,l.append u⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
theorem checked : ∀i : Fin 129,(stage i.val).valid (stage (i.val+1)) (12+i.val)=true :=
  by decide +kernel

theorem Carry.frame (h : Carry x b) (e : t≤129) :
    Lower (run x t) (b-41) (12+t) ∧ (stage t).holds (run x t) (b-41) := by
  induction t with
  | zero => exact ⟨h.1.west,h.initial⟩
  | succ i ih =>
    obtain ⟨l,p⟩ := ih (by omega)
    rw [←Nat.add_assoc]
    exact (Stage.advance l p (checked ⟨i,e⟩)).2

theorem Carry.step (h : Carry x b) : Carry (run x 129) (b-41) := by
  obtain ⟨l,v,p,m⟩ := h.frame (t:=129) (by decide)
  have r : 72≤(stage 129).width ∧ ∀q∈(stage 129).free,
      agree 72 ((stage 129).val q) wide=true := by decide +kernel
  exact ⟨l.phase (by decide),m.replace r.1 (r.2 _ p)⟩

theorem Carry.repeat (h : Carry x b) (n : Nat) :
    Carry (run x (129*n)) (b-41*↑n) := by
  induction n with
  | zero => simpa using h
  | succ i ih =>
    rw [show 129*(i+1)=129*i+129 by omega,run_add,
      show b-41*↑(i+1:Nat)=b-41*↑i-41 by omega]
    exact ih.step

theorem Carry.signal (h : Carry x b) (e : t=37 ∨ t=50 ∨ t=63) :
    run x t (b-21)=decide (t=50) := by
  obtain ⟨_,v,l,p⟩ := h.frame (by omega : t≤_)
  have u : 19<(stage t).width ∧ ∀q∈(stage t).free,
      ((stage t).val q).testBit 19=decide (t=50) := by
    rcases e with rfl|rfl|rfl <;> decide +kernel
  rw [show b-21=b-41+1+↑(19:Nat) by omega]
  exact (p 19 u.1).symm.trans (u.2 _ l)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Rail
