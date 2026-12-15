import Rule30.CompassBellCrestTempoFieldCarryRecurStream

/-! The marked one is exactly the joint high on the next pair.
At the second launch it is present as one physical Rule 30 bit.
The stationary trace characterizes all marked visits, including
the first visit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur
open Pulse (Word)
open Routing.Op (LeftEq)

def reply (x : Row) (k : Nat) := period*k+1100+delay (gate x k 0)
def mark (x : Row) (k : Nat) := run x (reply x k) (-1066)

theorem imageFacts (a b : Bool) :
    let v := Rule30.HiddenTile.Pace.roll (image a b) (delay a)
    v.testBit (28-delay a)=a ∧ v.testBit (29-delay a)=(!b) ∧
      v.testBit (34-delay a)=(a&&b) := by
  cases a <;> cases b <;> decide +kernel

variable {x y : Row} {m : Menu} {a b : Bool} {k t : Nat}

theorem facts (h : LeftEq x (cover b y)) :
    let u := run x 1100
    let v := run u (delay (x 0))
    Contacts u (-1100) (x 0) b ∧ u (-1063)=(!x 0) ∧
    v (-1067+↑(delay (x 0)))=b ∧ v (-1072)=x 0 ∧ v (-1071)=(!b) ∧
    v (-1066)=(x 0&&b) := by
  have g := start h
  have z := Duo.rolled g.arrive.2 (delay (x 0))
  have k := imageFacts (x 0) b
  have d := date (x 0)
  have r := g.cells false
  refine ⟨g.contacts,r.1,r.2,?_,?_,?_⟩
  · have p := (z (28-delay (x 0)) (by omega)).trans k.1
    rwa [show 0-1100+↑(delay (x 0))+↑(28-delay (x 0):Nat)=(-1072:Int) by omega] at p
  · have p := (z (29-delay (x 0)) (by omega)).trans k.2.1
    rwa [show 0-1100+↑(delay (x 0))+↑(29-delay (x 0):Nat)=(-1071:Int) by omega] at p
  have p := (z (34-delay (x 0)) (by omega)).trans k.2.2
  rwa [show 0-1100+↑(delay (x 0))+↑(34-delay (x 0):Nat)=(-1066:Int) by omega] at p

theorem Loaded.facts (h : Loaded m 0 x) (k : Nat) :
    let a := state m (x 0) k
    let b := m k
    let u := run x (period*k+1100)
    let v := run x (reply x k)
    Contacts u (-1100) a b ∧ u (-1063)=(!a) ∧
    v (-1067+↑(delay a))=b ∧ v (-1072)=a ∧ v (-1071)=(!b) ∧ mark x k=(a&&b) := by
  obtain ⟨u,e⟩ := h.live k
  dsimp only
  rw [←e,mark,reply,run_add x (period*k+1100),run_add x (period*k) 1100]
  exact Recur.facts u.covered

theorem Loaded.request (h : Loaded m 0 x) (k : Nat) :
    mark x k=(state m (x 0) k&&m k) := (h.facts k).2.2.2.2.2

theorem joint (a b : Bool) : (a=true ∧ result a b=true) ↔ (a&&b)=true := by
  cases a <;> cases b <;> decide

theorem Loaded.report (h : Loaded m 0 x) :
    signal (run x) t ↔ ∃k,t=anchor k+45 ∧ mark x (k+1)=true := by
  rw [h.signals.pair]
  apply exists_congr
  intro k
  rw [h.request]
  unfold emits
  rw [show state m (x 0) (k+1+1)=result (state m (x 0) (k+1)) (m (k+1)) by rfl,joint]

theorem answer (m : Menu) (k : Nat) :
    mark (initial m false) k=(state m false k&&m k) := by
  rw [(activated m false).1.request,(activated m false).2]

theorem ever (m : Menu) :
    (∃t,signal (run (initial m false)) t) ↔ ∃k,mark (initial m false) k=true := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨k,_,e⟩ := (Loaded.report (activated m false).1).mp h
    exact ⟨_,e⟩
  rintro ⟨k,h⟩
  cases k
  · rw [answer,state] at h
    contradiction
  rename_i k
  exact ⟨anchor k+45,(Loaded.report (activated m false).1).mpr ⟨_,rfl,h⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur
