import Rule30.WatchHeadCanalSoloLimitFourAdvice

/-! To select the second check instead of waiting through the third,
any input must differ at two or more sites from the late row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.LimitFour
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)

def early (x : Row) (j : Int) := Miss x j ∧ Has (run x 22) (j+2) 35 (Retry.slot true)

variable {x y : Row} {j : Int}

theorem lateMiddle (h : Three x j) :
    ∃a,Has (run x 11) (j+13) 28 a ∧ middle (a &&& ones 28)=true := by
  obtain ⟨a,b,p,q,r⟩ := h.1.screen
  rw [show j+24=j+2+22 by omega] at q
  have z := (h.2.1.project q).1
  rw [advice,Bool.and_eq_true] at r
  exact ⟨a,p,by simpa [z,h.ranks.1] using r.2⟩

theorem earlyMiddle (h : early y j) :
    candidate (label y j)=true ∧
      ∃a,Has (run y 11) (j+13) 28 a ∧ bad (a &&& ones 28)=false := by
  obtain ⟨a,b,p,q,r⟩ := h.1.screen
  have z : b &&& 8191=0x13aa := by
    rw [show 0x13aa=(Retry.slot true>>>22) &&& ones 13 by decide +kernel,
      show 8191=ones 13 by decide]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_shiftRight,Plan.Packed.ones_bit]
    by_cases l : i<13
    · rw [q i (by omega),h.2 _ (by omega)];congr 2;omega
    simp [l]
  rw [advice,Bool.and_eq_true] at r
  have g : candidate (label y j)=true ∧ bad (a &&& ones 28)=false := by
    simpa [z] using r.1
  exact ⟨g.1,a,p,g.2⟩

theorem distinguish (h : Three x j) (g : early y j)
    (p : label x j=14 ∨ label x j=30) (q : label y j=label x j+1) :
    extra x j≠extra y j := by
  intro e
  obtain ⟨a,hx,u⟩ := lateMiddle h
  obtain ⟨_,b,hy,v⟩ := earlyMiddle g
  have l : extra x j<64 := Plan.Packed.pack_lt _ _
  have f : excludes (label x j) (extra x j)=true := by
    rcases p with p|p
    · rw [p];exact joint14 ⟨_,l⟩
    rw [p];exact joint30 ⟨_,l⟩
  unfold excludes at f
  cases z : mode (label x j) (extra x j)
  · rw [z] at f
    have r := guard h.1 rfl false hx f
    simp [keep,u] at r
  rw [z] at f
  have r := guard g.1 e.symm true hy (by rw [q];exact f)
  simp [keep,v] at r

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.LimitFour
