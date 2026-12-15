import Rule30.MovingLinkHandoff

/-! The two seeds differ at one literal cell. The renewed marker can
receive a later pulse through the new link subject to the actual future
orbit. The particular zero extension here locks instead. -/
namespace Rule30.MovingLink
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

variable {x : Row} {d : Int}

theorem switch (d : Int) (v : Bool) (j : Int) : lay d 3 (seed v) j =
    if j=d+28 then v else lay d 3 fuel j := by
  by_cases h : j≤d
  · rw [if_neg (by omega),lay,lay,if_pos h,if_pos h]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=d+1+↑i := ⟨(j-d-1).toNat,by omega⟩
  rw [upper,upper]
  split
  · have a : i=27 := by omega
    rw [a]
    cases v <;> decide +kernel
  cases v
  · rfl
  rw [seed,if_pos rfl,Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega),
    Bool.xor_false]

theorem arrival (h : Loaded x d 128 (seed true)) (n : Nat) :
    First x (d-41*↑n) (112+129*n) ∧ Pulse (run x (112+129*n)) (d-41*↑n) :=
  deliver (selected h).1 (selected h).2 n

theorem through {k : Nat} (h : Loaded x d 125 fuel) (n : Nat)
    (v : trace (run x 53) (d+41) 3 k)
    (w : Pulse (run (run x 53) k) (d+41)) :
    First x (d-41*↑n) (53+(k+129*(n+1))) ∧
      Pulse (run x (53+(k+129*(n+1)))) (d-41*↑n) := by
  have a := deliver v w (n+1)
  rw [show d+41-41*↑(n+1:Nat)=d-41*↑n by omega] at a
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [run_add]
    exact a.1.1
  · intro t l
    by_cases e : t<53
    · exact (renewed h).1.dark n t e
    rw [show t=53+(t-53) by omega,run_add]
    exact a.1.2 _ (by omega)
  rw [run_add]
  exact a.2

private def stopped (_ y : Nat) := y%2^52 == 0x34f64c7e4ea38

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certified : inspect stopped 187 3 fuel=true := by decide +kernel

theorem terminal (h : Loaded x d 239 fuel) :
    trace x d 3 187 ∧ Locked (run x 187) (d+41) 7 := by
  obtain ⟨a,z,q,g⟩ := inspected certified d
  rw [stopped,beq_iff_eq] at q
  have e (i : Nat) (l : i<52) :
      run x 187 (d+1+↑i)=(0x34f64c7e4ea38:Nat).testBit i := by
    rw [h.replay _ _ (by omega),g,upper,←q,Nat.testBit_mod_two_pow,
      decide_eq_true l,Bool.true_and]
  have tr := h.clean (by decide) a
  refine ⟨tr,?_,0x1a7,by decide,?_⟩
  · intro i
    by_cases l : i<41
    · have w : ∀ i : Fin 41,
          (0x34f64c7e4ea38:Nat).testBit (40-i.val)=ground 7 i.val := by
        decide +kernel
      rw [show d+41-↑i=d+1+↑(40-i:Nat) by omega,e _ (by omega)]
      exact w ⟨i,l⟩
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i=j+41 := ⟨i-41,by omega⟩
    rw [show d+41-↑(j+41:Nat)=d-↑j by omega,(tr.2.phase (u:=8) (by decide)),
      ground,ground,skew]
  intro i l
  have w : ∀ i : Fin 11, (0x1a7:Nat).testBit i.val=
      (0x34f64c7e4ea38:Nat).testBit (41+i.val) := by decide +kernel
  rw [show d+41+1+↑i=d+1+↑(41+i:Nat) by omega,e _ (by omega)]
  exact w ⟨i,l⟩

theorem asleep (h : Loaded x d 239 fuel) : Off x d := by
  apply (terminal h).1.off
  intro n t
  have e := (terminal h).2.forever (n+1) t
  rwa [show d+41-41*↑(n+1:Nat)=d-41*↑n by omega] at e

end Rule30.MovingLink
