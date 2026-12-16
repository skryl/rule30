import Rule30.QueueVetoParityAlarm
import Rule30.CopperGuardIntervention
import Rule30.WatchHeadCanalNeedleReject

/-! A separate diagnostic at the actual generated command.
Changing the raw head eliminates every parse with the old head
and reverses the eventual contact bit. It can disturb other
parts of the sender, so full alarm reversal is claimed only
for an edit at the later reservation. -/
namespace Rule30.QueueVeto.Parity
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)

variable (w : Word) (b : Bool)

def view : Row := fun i =>
  Copper.flip (run (start w b) (activation w b)) (port w b (activation w b))
    (i+↑(activation w b)-site w b)

theorem spot :
    run (start w b) (activation w b) (port w b (activation w b))=bit w b := by
  have g := repeating w b 0 (Int.le_refl _)
  rw [Int.add_zero,Int.add_zero,value] at g
  exact g.symm

theorem switched :
    Rightmost (view w b) ((sender w b).row (time w b (cursor w)))
      ((sender w b).tap (cursor w+1)) := by
  constructor
  · rw [raw,tap _ _ _ (Nat.le_refl _),view,←show pin w=ref.tap (cursor w+1) from rfl,
      ←port,Copper.flip,if_pos rfl,spot]
    simp
  intro i l
  rw [tap _ _ _ (Nat.le_refl _)] at l
  change pin w<i at l
  rw [view,Copper.flip,if_neg (by unfold port;omega),start,Copper.translate,
    show site w b+(i+↑(activation w b)-site w b)=i+↑(activation w b) by omega]
  rfl

theorem vetoHead (m j : Nat) (u : Word) :
    ¬parse (sender w b) m (view w b) j (b::u)=true := by
  have e : (sender w b).E+time w b (cursor w)=
      age (cursor w) (b::(!b)::false::copies (padding w)) := priced w b
  exact Queue.Binary.noHead e (switched w b) j u

def changed (t i : Nat) := CopperGuard.altered (start w b) t (pin w-site w b) i

theorem flipAlong (t : Nat) (l : t≤date w b) :
    changed w b t (date w b) (atSite w.length)= !bit w b ∧
    ∀ i>atSite w.length, changed w b t (date w b) i=contact w b i := by
  have a := CopperGuard.along (start w b) t (pin w-site w b) _ l
  rw [show pin w-site w b+↑(date w b)=atSite w.length by
    have := locate w b;unfold port at this;omega] at a
  have h := Bool.eq_not_of_ne a.1
  rw [←contact,value] at h
  exact ⟨h,a.2⟩

theorem vetoCommand :
    changed w b (activation w b) (date w b) (atSite w.length)= !bit w b :=
  (flipAlong w b _ (Nat.le_of_lt (activeEarly w b))).1

end Rule30.QueueVeto.Parity
