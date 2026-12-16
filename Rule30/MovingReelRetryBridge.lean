import Rule30.MovingReelRetryRead

/-! A fixed receiver for the Fuse inputs whose second emitted
letter is true. One scheduled generated command controls every
repetition. The detector is tested at all ordinary times. -/
namespace Rule30.MovingReel
namespace Retry
namespace Bridge
open Rotor.Front.Pair.Compass
open Packet (Has)
open Copper.Fuse (count epoch)

variable (n : Nat) (v : Bool)

def first := CTS.initial Copper.Flag.program (word n v)
def runup := lead ((dock n).time+24) (dock n).m
def date (k : Nat) := runup n+speed*k+13
def alarm (k : Nat) := runup n+speed*k+1120

theorem arrival (k : Nat) :
    let y := run (row n v) (date n k)
    y 2=(!(!v && decide (k%2=1))) ∧ Has y 3 4 (if v then 6 else 3) :=
  ((dock n).passage v).packet (dock n).even k

theorem signal (t : Nat) :
    let r := ∃k,t=runup n+14487+26734*k
    (lamp.fires (run (row n v) t) ↔ v=false ∧ r) ∧
    (watch (row n v) t ↔ v=false ∧ r) := by
  have h := (dock n).report v t
  rw [Dock.contact] at h
  exact h

theorem retry (k : Nat) :
    let a := run (row n false) (date n (2*k))
    let b := run (row n false) (date n (2*k+1))
    Has a 3 4 3 ∧ Has b 3 4 3 ∧ a 2=true ∧ b 2=false ∧
    ¬ lamp.fires (run (row n false) (alarm n (2*k))) ∧
    lamp.fires (run (row n false) (alarm n (2*k+1))) := by
  have u := arrival n false (2*k)
  have w := arrival n false (2*k+1)
  dsimp only at u w ⊢
  rw [show 2*k%2=0 by omega] at u
  rw [show (2*k+1)%2=1 by omega] at w
  refine ⟨u.2,w.2,u.1,w.1,?_,?_⟩
  · intro h
    obtain ⟨_,j,e⟩ := (signal n false _).1.mp h
    unfold alarm speed at e;omega
  exact (signal n false _).1.mpr ⟨rfl,k,by unfold alarm speed;omega⟩

theorem quiet (t : Nat) :
    ¬lamp.fires (run (row n true) t) ∧ ¬watch (row n true) t :=
  ⟨fun h => (by decide : true≠false) ((signal n true _).1.mp h).1,
    fun h => (by decide : true≠false) ((signal n true _).2.mp h).1⟩

theorem exactSignal :
    (lamp.eventually (row n v) ↔ Halts CTS.next CTS.halted (first n v)) ∧
    (lamp.eventually (row n v) ↔ Halts CTS.next Copper.Flag.detected (first n v)) ∧
    (lamp.eventually (row n v) ↔ run (row n v) (dock n).time (dock n).pin=false) := by
  have e : lamp.eventually (row n v) ↔ v=false := by
    constructor
    · rintro ⟨t,h⟩
      exact ((signal _ _ _).1.mp h).1
    intro h
    exact ⟨_,(signal n v _).1.mpr ⟨h,0,rfl⟩⟩
  have z : lamp.eventually (row n v) ↔ Copper.Duo.active v true := by
    rw [e,Copper.Duo.active,Bool.and_true]
  obtain ⟨a,b⟩ := Copper.Fuse.outcome n v true
  exact ⟨z.trans a.symm,z.trans b.symm,by rw [row,Dock.contact];exact e⟩

end Bridge
end Retry
end Rule30.MovingReel
