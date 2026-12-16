import Rule30.DoubleRelayBobbinTrackHeddlePaceBound

/-! The upper gap is attained even after all three input sites
have been delivered. The remaining tail is entirely arbitrary. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace
set_option Elab.async false
set_option maxRecDepth 40000

def far := 0xa79b1d3d598c9abb0130edc9575e4931e/4

def last (east : Row) := Settle.patch 577 far east

theorem sameBoard (east : Row) :
    board (last east) (fun _ => false)=last east := by
  have e : far%2^104=payload (fun _ => false) := by decide +kernel
  funext i
  by_cases g : i<106
  · rw [board,←e]
    simp only [last,Settle.patch,install]
    split
    · rfl
    split
    · rfl
    rw [if_pos (by omega),if_pos (by omega),Nat.testBit_mod_two_pow,
      decide_eq_true (by omega),Bool.true_and]
  rw [board,Settle.patch,install,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem sharp (east : Row) (t : Nat) (l : 520≤t) (u : t≤575) :
    signal (last east) t ↔ t=520 ∨ t=575 := by
  have h := held (last east) (fun _ => false)
  rw [sameBoard] at h
  have f : ∀j : Fin 6,
      let a := Settle.rounds far (47+j.val)
      (a.testBit 3=false ∧ a.testBit 4=false) ↔ j.val=0 ∨ j.val=5 := by decide +kernel
  have w := f ⟨t/11-47,by omega⟩
  dsimp only at w
  rw [show 47+(t/11-47)=t/11 by omega] at w
  have r := Settle.throughRounds h.1 (Settle.launched 577 far east).2 (t/11) 5 (by omega)
  rw [r 3 (by decide),r 4 (by decide)] at w
  rw [report h,show contact (last east) (t/11) ↔ _ from w]
  omega

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace
