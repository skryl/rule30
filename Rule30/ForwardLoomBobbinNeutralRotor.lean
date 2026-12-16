import Rule30.ForwardLoomBobbinNeutralBound
import Rule30.ForwardLoomBobbinRotorSeven

/-! Eight sweeps suffice to rule out even one quiet inserted high
anywhere in the seven recurring residue words of the short Rotor. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Neutral
open Action (act)
set_option Elab.async false

def wheel (s : State) : Nat → Tape
  | 0 => []
  | n+1 => s.write :: wheel (Chain.fast s.write s.ones) n

theorem wheelStep (s : State) (n : Nat) :
    wheel s (n+1)=s.write :: wheel (Fifo.turn s) n := by
  rw [wheel,Chain.fast.eq];rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
theorem short (j : Nat) (l : j<7) :
    let s := turns Rotor.cut j
    check dead (wheel s 8) s.ones=true := by
  rw [←Chain.advance.eq]
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem allStages (j : Nat) :
    let s := turns Rotor.cut j
    check dead (wheel s 8) s.ones=true := by
  obtain ⟨k,l,h⟩ : ∃ k,k<7 ∧ turns Rotor.cut j=turns Rotor.cut k := by
    induction j with
    | zero => exact ⟨0,by decide,rfl⟩
    | succ j ih =>
      obtain ⟨k,l,h⟩ := ih
      rw [turns,h,←turns]
      by_cases f : k.succ=7
      · rw [f,Rotor.turnsSeven];exact ⟨0,by decide,rfl⟩
      exact ⟨k+1,by omega,rfl⟩
  rw [h]
  exact short k l

theorem rotor {j : Nat} {x y w : Tape}
    (e : x++y=(turns Rotor.cut j).ones)
    (h : Quiet (act x (wheel (turns Rotor.cut j) 8)) w) : w=[] := by
  have z := allStages j
  dsimp only at z
  rw [←e] at z
  let s := turns Rotor.cut j
  exact absent (p:=(send s.write x).write)
    (s:=act (send s.write x).ones (wheel (Chain.fast s.write s.ones) 7)) h (cut z)

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Neutral
