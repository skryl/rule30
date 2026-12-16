import Rule30.QueueVetoFrontVeto
import Rule30.CopperGuardIntervention
import Rule30.WatchHeadCanalNeedleReject

/-! An edit on the actual generated head rules out every
parse with that original first bit. On the direct placement
it also reaches the later sender coordinate. It might
disturb the western medium along the way. -/
namespace Rule30.QueueVeto.Frontier
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)

variable (p : Route) (w : Word) (b : Bool)

def view : Row := fun i =>
  Copper.flip (run (start p w b) (activation w b))
    (point p w b (activation w b) (pin w b)) (point p w b (activation w b) i)

theorem switched :
    Rightmost (view p w b) ((sender p w b).row (activation w b))
      ((sender p w b).tap (rank w.length)) := by
  constructor
  · rw [raw,tap _ _ _ _ (Nat.le_refl _),
      ←show pin w b=(ref w b).tap (rank w.length) from rfl,view,Copper.flip,
      if_pos rfl,liveRead]
    simp
  intro i l
  rw [tap _ _ _ _ (Nat.le_refl _)] at l
  change pin w b<i at l
  rw [view,Copper.flip,if_neg (by unfold point;omega),observe,read]

theorem vetoHead (m j : Nat) (u : Word) :
    ¬parse (sender p w b) m (view p w b) j (bit w b::u)=true := by
  have e : (sender p w b).E+activation w b=
      age (command w.length) (bit w b::(if bit w b then [false] else [])) := by
    change entry w b+_=_
    rw [activationAge]
    cases bit w b <;> rfl
  exact Queue.Binary.noHead e (switched p w b) j u

def changed (t i : Nat) :=
  CopperGuard.altered (start direct w b) t (pin w b-site direct w b) i

theorem reversal :
    changed w b (activation w b) (date w b) (origin w.length)= !bit w b := by
  have a := CopperGuard.along (start direct w b) (activation w b) (pin w b-site direct w b)
    (date w b) (Nat.le_of_lt (earlier w b))
  have q := align direct w b
  change pin w b+↑(date w b)-site direct w b=origin w.length at q
  rw [show pin w b-site direct w b+↑(date w b)=origin w.length by omega] at a
  have h := Bool.eq_not_of_ne a.1
  change changed w b _ _ _= !contact direct w b (origin w.length) at h
  rw [value] at h
  exact h

end Rule30.QueueVeto.Frontier
