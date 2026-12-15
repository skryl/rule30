import Rule30.ForwardLoomReelQueue

/-! A full cyclic tag certificate for the draining table [ε].
It uses the instantaneous end word as its detector. -/
namespace Rule30.ForwardLoom.Reel
open CTS

def drain : Program := ⟨1,by decide,fun _ => []⟩

theorem pop (c : Config drain) : (next c).tape=c.tape.drop 1 := by
  rcases c with ⟨p,_|⟨b,w⟩⟩
  · rfl
  cases b <;> simp [next,drain]

def simulation : Simulation (@next drain) (@halted drain) (alert .last) where
  Rel c x := State x c.tape
  finish := by
    intro c x h e
    exact ⟨period*c.tape.length,(h.endTime _).mpr rfl⟩
  advance := by
    intro c x h e
    have l : 1≤c.tape.length := by
      unfold halted at e
      cases g : c.tape
      · contradiction
      simp
    refine ⟨period*1,by decide,?_,?_⟩
    · rw [pop]
      exact h.after l
    intro j t
    rw [h.endTime]
    unfold period at *
    omega

def certificate : Certificate drain where
  encoding := code
  detector := alert .last
  sim := simulation
  init w := starts w

theorem halting (w : Word) :
    Halts next halted (initial drain w) ↔ (alert .last).eventually (code.row w) :=
  certificate.correct w

end Rule30.ForwardLoom.Reel
