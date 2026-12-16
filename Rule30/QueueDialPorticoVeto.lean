import Rule30.QueueDialPorticoWatch

/-! At opening, toggling one western cell preserves the entire guard history and reverses the result. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portico
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed


variable (p : CTS.Program) (w : Word) (n : Nat)

def changed := Flare.Copy.flip (opening p w n) (key p w n)

theorem twin (t : Nat) :
    Rightmost (frame (changed p w n) t) (rest p w n t) (key p w n) := by
  apply Ruler.front _ t
  refine ⟨by simp [changed,Flare.Copy.flip],?_⟩
  intro i l
  rw [changed,Flare.Copy.flip,if_neg (by omega)]

theorem same (t : Nat) :
    matchWord p w n (frame (changed p w n) t)=matchWord p w n (rest p w n t) := by
  apply Bool.eq_iff_iff.mpr
  rw [window,window]
  exact forall_congr' fun i => forall_congr' fun l => by rw [(twin p w n t).2 i l]

theorem aligned (t : Nat) :
    stopped p w n (changed p w n) t ↔ t=delay p w n := by
  simp only [stopped,same]
  exact exactTime ..

theorem flip (t : Nat) :
    hot p w n (frame (changed p w n) t)=(!hot p w n (rest p w n t)) := by
  rw [hot,hot,Bool.eq_not_of_ne (twin p w n t).1]
  exact (show ∀a b : Bool, ((!a) == b)=(!(a == b)) by decide) _ _

theorem intervention (live : flow p w n≠[]) :
    signal p w n (changed p w n) ↔ (flow p w n).head?≠some true := by
  have g : signal p w n (changed p w n) ↔
      (!hot p w n (rest p w n (delay p w n)))=true := by
    constructor
    · rintro ⟨t,h,f⟩
      rw [(aligned p w n t).mp h,flip] at f
      exact f
    intro f
    exact ⟨_,(aligned p w n _).mpr rfl,by rw [flip];exact f⟩
  rw [g,Ne,←result p w n live]
  have u : signal p w n (opening p w n) ↔ hot p w n (rest p w n (delay p w n))=true := by
    constructor
    · rintro ⟨t,h,f⟩
      rw [(exactTime p w n t).mp h] at f
      exact f
    exact fun f => ⟨_,earliest p w n,f⟩
  rw [u];simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portico
