import Rule30.CouplerFlareEdits

/-! The third rewrite appends the second literal 0110. On this
board its four physical tap values are complemented. Its entire
moving suffix survives erasure of the incoming first data low. -/
namespace Rule30.Coupler.FlareMark.Repeat
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false


def nextValue (y : Row) : Word := [y 2899,y 2895,y 2894,y 2891]

theorem tapRanks :
    let c := sender 0 true
    c.tap 6=21 ∧ c.tap 7=17 ∧ c.tap 8=16 ∧ c.tap 9=13 :=
  ⟨locate 0 true 6 12 (by decide +kernel),locate 0 true 7 8 (by decide +kernel),
    locate 0 true 8 7 (by decide +kernel),locate 0 true 9 4 (by decide +kernel)⟩

theorem complement :
    nextValue (run (board 0 true) 2878)=Siren.flag.map Bool.not := by
  have h := reading 0 true 2878
  have a : run (board 0 true) 2878 2899=(Ray.walk (bits true) 2878).testBit 12 := h 12
  have b : run (board 0 true) 2878 2895=(Ray.walk (bits true) 2878).testBit 8 := h 8
  have c : run (board 0 true) 2878 2894=(Ray.walk (bits true) 2878).testBit 7 := h 7
  have d : run (board 0 true) 2878 2891=(Ray.walk (bits true) 2878).testBit 4 := h 4
  rw [nextValue,a,b,c,d]
  decide +kernel

theorem generatedAgain :
    Binary.elapsed program [true] 3=1439 ∧
    (current true 2).tape=[true,true,false] ∧
    (current true 3).tape=[true,false]++Siren.flag ∧
    Binary.parse (sender 0 true) 4 ((sender 0 true).row 1439) 3
      ([true,false]++Siren.flag)=true ∧
    nextValue (run (board 0 true) 2878)=Siren.flag.map Bool.not :=
  ⟨rfl,rfl,rfl,(moves 0 3).2.1,complement⟩

theorem preserved (t : Nat) (i : Int) (l : 19+↑t<i) :
    history erase (1230+t) i=run (board 0 true) (1230+t) i := by
  rw [later,lost,run_add]
  apply light_cone
  intro j h _
  rw [Flare.Copy.flip,if_neg (by omega)]

theorem transmitted :
    nextValue (history erase 2878)=Siren.flag.map Bool.not := by
  have g : ∀ i : Int,1667<i →
      history erase 2878 i=run (board 0 true) 2878 i := preserved 1648
  rw [←complement,nextValue,nextValue,g _ (by decide),g _ (by decide),g _ (by decide),
    g _ (by decide)]

theorem arrival :
    Resend.arrival (history blank 1230) (site 0) ∧
    Port.pulse (history blank 1230) (site 0) ∧
    ¬Resend.arrival (history erase 1230) (site 0) ∧
    ¬Port.pulse (history erase 1230) (site 0) := by
  have h := contacts 0 1230 (by decide)
  have a := h.1.mpr (.inr rfl)
  have e : run (board 0 true) 1230 19=false := a.2
  have g : history erase 1230 19=true := by
    rw [lost,Flare.Copy.flip,if_pos rfl,e];rfl
  rw [live]
  exact ⟨a,h.2.mpr rfl,fun b => (show true≠false by decide) (g.symm.trans b.2),
    fun b => (show true≠false by decide) (g.symm.trans b.2.2)⟩

end Rule30.Coupler.FlareMark.Repeat
