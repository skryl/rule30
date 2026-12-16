import Rule30.CompassBellApertureSevenSoundPortRivetFreeLate
import Rule30.CompassBellApertureSevenSoundPortRivetFreeEdit

/-! The four Boolean input pairs all occur at actual first
contacts with one literal six-bit input format. The alarm
and pulse are local functions of each row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Free

def witness : Bool → Bool → Nat
  | false,false => 14
  | false,true => 0
  | true,false => 78
  | true,true => 8

def short (a b : Bool) := code.row (bits (witness a b) 6)

theorem realized (a b : Bool) :
    (run (short a b) 20 1,run (short a b) 20 3)=(a,b) ∧
    Report (run (short a b) 25) a b ∧
    (∀t<25,Healthy (run (short a b) t) t) := by
  have t : ∀p q,
      (witness p q).testBit 0=false ∧ witness p q<2^7 ∧
      (drive (witness p q) 20).testBit 0=p ∧ (drive (witness p q) 20).testBit 2=q := by
    decide +kernel
  obtain ⟨l,u,v,w⟩ := t a b
  rw [short,unpack l u]
  have h : Entry (packed (witness a b)) := enter l
  have e := (written _).before h
  have f : run (packed (witness a b)) 20 1=a := (e 0).trans v
  have g : run (packed (witness a b)) 20 3=b := (e 2).trans w
  have m := judge h
  rw [f,g] at m
  exact ⟨by rw [f,g],m,fun _ i=>silence h i⟩

theorem observer (w : List Bool) :
    let x := code.row w
    (lost x ↔ heard x) ∧ (heard x ↔ ∃j,launch x j=true) ∧
    (∀t,Loss x t ↔ ∃j,First x j ∧ t=date j) := by
  rw [encoded]
  exact ⟨clock (armed _),exact (armed _),fun _=>timing (armed _)⟩

end Free

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
