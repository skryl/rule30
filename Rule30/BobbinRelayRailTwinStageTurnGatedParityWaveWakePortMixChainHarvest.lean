import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainCode

/-!
Odd parity in the D−4 lane by taking adjacent differences of ordinary controls.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A lower lane one more pair west than the ordinary arithmetic control. -/
def crop (x : Row) (o d : Int) (t k : Nat) := rail x o (t+4*k) (d-4)

variable {x : Row} {o d : Int} {T t p n : Nat}

theorem neighbor (g : Toggle x o d T p) (l : T≤t) :
    rail x o t (d-4)=(Write.control x o d t ^^ Write.control x o d (t+1)) := by
  have m := tick x o t (d-3)
  rw [show d-3+2=d-1 by omega,show d-3+1=d-2 by omega,
    (g t l).2,(g (t+1) (by omega)).2,Bool.or_false] at m
  have a : rail x o t (d-3)=rail x o t (d-2) := by
    cases u : rail x o t (d-3) <;> cases v : rail x o t (d-2) <;> simp [u,v] at m ⊢
  have y := tick x o t (d-4)
  rw [show d-4+2=d-2 by omega,show d-4+1=d-3 by omega,a] at y
  unfold Write.control
  rw [y]
  cases rail x o t (d-4) <;> cases rail x o t (d-2) <;> rfl

theorem adjacent (g : Toggle x o d T p) (l : T≤t) (n : Nat) :
    Write.parity (crop x o d t) n=
      (Write.parity (Write.samples x o d t) n ^^ Write.parity (Write.samples x o d (t+1)) n) := by
  rw [←Write.combine]
  apply Write.agrees
  intro k _
  rw [crop,neighbor g (by omega),Write.samples,Write.samples,
    show t+1+4*k=t+4*k+1 by omega]

theorem harvest (g : Toggle x o d T (4*n)) (l : T≤t) :
    ∃e≤2,Write.parity (crop x o d (t+e)) n=true := by
  have q := (g t l).1
  rw [Write.quarter g l,←Write.swap (fun s j => Write.samples x o d (t+s) j)] at q
  let a := fun i => Write.parity (Write.samples x o d (t+i)) n
  have u : Write.parity a 4=true := by
    cases z : Write.parity a 4 with
    | true => rfl
    | false =>
      change (Write.parity a 4 ^^ rail x o t d)=(!rail x o t d) at q
      rw [z,Bool.false_xor] at q
      cases h : rail x o t d <;> simp [h] at q
  have v : (a 0 ^^ a 1)=true ∨ (a 2 ^^ a 3)=true := by
    simp only [Write.parity,Bool.false_xor] at u
    cases b : a 0 <;> cases c : a 1 <;> cases y : a 2 <;> cases z : a 3 <;>
      simp [b,c,y,z] at u ⊢
  rcases v with h|h
  · exact ⟨0,by decide,(adjacent g (show T≤t+0 by omega) _).trans h⟩
  exact ⟨2,by decide,(adjacent g (show T≤t+2 by omega) _).trans h⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
