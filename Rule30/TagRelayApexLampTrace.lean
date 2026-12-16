import Rule30.TagRelayApexLamp

/-! A tick-by-tick orbit for the pin experiment. The replacement
happens in the observed row, before that row evolves. Every other
site and all other ticks obey Rule 30. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp
open Serial (Edits)
open Retry (sent delivered)
set_option Elab.async false

def trace (x : Row) (e : Edits) (t : Nat) : Row :=
  let n := t/541959
  let s := t%541959
  let y := Serial.frame x e n
  if s<440031 then run y s else run (Serial.applyAt y (e n)) (s-440031)

theorem before (x : Row) (e : Edits) (n j : Nat) (h : j<440031) :
    trace x e (541959*n+j)=run (Serial.frame x e n) j := by
  unfold trace
  rw [show (541959*n+j)/541959=n by omega,show (541959*n+j)%541959=j by omega]
  exact if_pos h

theorem suffix (x : Row) (e : Edits) (n j : Nat) (h : j≤101928) :
    trace x e (Retry.tick n+j)=run (Serial.applyAt (Serial.frame x e n) (e n)) j := by
  by_cases a : j=101928
  · rw [show Retry.tick n+j=541959*(n+1)+0 by unfold Retry.tick;omega,before _ _ _ _ (by decide),
      a,run,Serial.frame]
  unfold trace Retry.tick
  rw [show (541959*n+440031+j)/541959=n by omega,
      show (541959*n+440031+j)%541959=440031+j by omega]
  simp only [if_neg (show ¬440031+j<440031 by omega),Nat.add_sub_cancel_left]

theorem sample (x : Row) (e : Edits) (n : Nat) :
    trace x e (Retry.tick n) 42512=delivered x e n := by
  rw [←Nat.add_zero (Retry.tick n),suffix _ _ _ _ (by decide)]
  rfl

theorem raw (x : Row) (t : Nat) : trace x Serial.quiet t=run x t := by
  let n := t/541959
  by_cases h : t%541959<440031
  · have a := before x Serial.quiet n (t%541959) h
    rw [Serial.raw,←run_add,show 541959*n+t%541959=t by unfold n;omega] at a
    exact a
  have a := suffix x Serial.quiet n (t%541959-440031) (by omega)
  rw [Serial.raw,show Serial.quiet n=none from rfl,Serial.untouched,←run_add,←run_add,
    show 541959*n+(440031+(t%541959-440031))=t by unfold n;omega,
    show Retry.tick n+(t%541959-440031)=t by unfold Retry.tick n;omega] at a
  exact a

theorem transition (x : Row) (e : Edits) (t : Nat) (j : Int) :
    trace x e (t+1) j≠Rule30.step (trace x e t) j ↔
      ∃n,t+1=Retry.tick n ∧ j=42512 ∧ e n=some (!sent x e n) := by
  let n := t/541959
  have a : 541959*n≤t ∧ t<541959*(n+1) := by unfold n;omega
  have b : (∃k,t+1=Retry.tick k ∧ j=42512 ∧ e k=some (!sent x e k)) ↔
      t+1=Retry.tick n ∧ j=42512 ∧ e n=some (!sent x e n) := by
    constructor
    · rintro ⟨k,u,v,w⟩
      rw [show n=k by unfold Retry.tick at u;omega]
      exact ⟨u,v,w⟩
    exact fun s => ⟨n,s⟩
  rw [b]
  rcases Nat.lt_trichotomy (t+1) (Retry.tick n) with l|l|l
  · have r : t=541959*n+(t-541959*n) := by omega
    have s : t-541959*n+1<440031 := by unfold Retry.tick at l;omega
    rw [r,Nat.add_assoc,before _ _ _ _ s,before _ _ _ _ (by omega),run]
    simp [show 541959*n+(t-541959*n+1)≠Retry.tick n by omega]
  · have r : t=541959*n+440030 := by unfold Retry.tick at l;omega
    rw [l,←Nat.add_zero (Retry.tick n),suffix _ _ _ _ (by decide),r,before _ _ _ _ (by decide)]
    exact (Serial.one _ _ _).trans (by simp [Retry.sent])
  have r : t=Retry.tick n+(t-Retry.tick n) := by omega
  have s : t-Retry.tick n+1≤101928 := by unfold Retry.tick at *;omega
  rw [r,Nat.add_assoc,suffix _ _ _ _ s,suffix _ _ _ _ (by omega),run]
  simp [show Retry.tick n+(t-Retry.tick n)+1≠Retry.tick n by omega]

/-- After the last replacement, the entire trajectory is an ordinary
orbit, including trials on rejected packets. -/
theorem later (x : Row) (e : Edits) (s : Nat)
    (g : ∀n,s<Retry.tick n → e n=none) (t : Nat) :
    trace x e (s+t)=run (trace x e s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [←Nat.add_assoc,run,←ih]
    funext j
    apply Classical.byContradiction
    intro h
    obtain ⟨n,l,_,z⟩ := (transition _ _ _ _).mp h
    rw [g _ (by omega)] at z
    contradiction

end Rule30.TagRelay.Apex.Pin.Lamp
