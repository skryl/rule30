import Rule30.ForwardLoomSwitchTape

/-! With no commands left the three states propagate on a common
periodic plate. The receiver remains undisturbed until arrival. -/
namespace Rule30.ForwardLoom.Switch
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite)
open Center.Reverse (word)

variable {x : Row} {b : State} {n k : Nat}

private def route : State → Nat
  | .third => 0x9ffffff
  | _ => 0x23c33278f0ccf

set_option maxRecDepth 4096 in
private theorem coasts (b : State) (z : Nat) (h : Holds b z) :
    (preimage 10 (route b) b 52).testBit z=true := by
  cases b <;> rw [Holds] at h
  · rcases h with rfl|rfl <;> decide +kernel
  · rw [h];decide +kernel
  rw [h];decide +kernel

theorem Packet.rest (h : Packet x (n+2) b) :
    Packet (run x 52) n b ∧ Clear x (atSite n) 52 := by
  apply execute (w:=10) (f:=route b) (by decide) (by cases b <;> decide +kernel)
  have q : drift (route b) 52=26 := by cases b <;> decide +kernel
  rw [show atSite n+drift (route b) 52=atSite (n+2) by dsimp [atSite,site];omega]
  constructor
  · apply h.1.phase
    dsimp [phaseAt]
    omega
  exact coasts b _ h.read

theorem Packet.walk (h : Packet x (2*k) b) :
    Packet (run x (52*k)) 0 b ∧ ∀ s<52*k, Toggle.Clear (run x s) (52*k-s) := by
  induction k generalizing x with
  | zero => exact ⟨h,fun _ a => False.elim (by omega)⟩
  | succ k ih =>
    rw [Nat.mul_succ] at h ⊢
    obtain ⟨p,q⟩ := h.rest
    obtain ⟨a,v⟩ := ih p
    constructor
    · rw [Nat.add_comm,run_add]
      exact a
    intro s hs
    by_cases t : s<52
    · intro i hi
      rw [q s t i (by dsimp [atSite,site];omega),Toggle.plain]
      apply same
      dsimp [atSite,site]
      omega
    have r := v (s-52) (by omega)
    rw [←run_add,show 52+(s-52)=s by omega,show 52*k-(s-52)=52*k+52-s by omega] at r
    exact r

theorem Packet.receive (h : Packet x 0 b) :
    (b=.first → first (Toggle.join x 0) 16) ∧ (b≠.first → ¬rings (Toggle.join x 0)) := by
  cases b
  · exact ⟨fun _ => Toggle.acceptPacket h,fun e => False.elim (e rfl)⟩
  · exact ⟨(fun e => nomatch e),fun _ => Toggle.rejectPacket h⟩
  refine ⟨(fun e => nomatch e),fun _ => ?_⟩
  apply Toggle.captured (Toggle.meet x).1
  right
  rw [(Toggle.meet x).2,←Register.clip _ _ (by decide : 8≤10)]
  change 2+16*(word x (atSite 0) 10%2^8)=0xad2
  rw [show word x (atSite 0) 10=429 from h.read]

end Rule30.ForwardLoom.Switch
