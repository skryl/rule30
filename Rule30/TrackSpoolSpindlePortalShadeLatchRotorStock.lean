import Rule30.TrackSpoolSpindlePortalShadeLatchRotorScript

/-!
Give the eight-state loader an arbitrary continuation. The field
records depend on single input bits. The command preparation depends
on the record count and the independent flag. Every natural register
visit is on this one initial tape, with the rest of the program intact.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade.Latch.Rotor
open Grid.Revisit.ClockRail.Machine

def seed (z : List Bool) (b : Bool) (s : Tape) : Tape :=
  Rec.concat (fun _=>false) 3
    (Renew.adapter .keep (Restart.load (Binary.Field.script z) (install b s)))

def equip (m : Nat) (b : Bool) (s : Tape) :=
  Repeat.unscan (pulse.take 4) (Binary.Field.late m (install b s))

theorem layout (z : List Bool) (b : Bool) (s : Tape) :
    drop (seed z b s) 22=Binary.Field.deck z (equip z.length b s) := by
  unfold seed Renew.adapter
  rw [show 22=3+19 by rfl,Rec.split,Rec.tail,Rec.tail,Binary.Field.loaded,
    Binary.Field.prepared]
  rfl

theorem beginAt (z : List Bool) (b : Bool) (s : Tape) :
    Restart.At (steps (seed z b s) (age z.length)) (base z.length)
      (Binary.Field.tally z false,false) (install b s) := by
  have p : drop (seed z b s) (2+1)=Renew.adapter .keep
      (Restart.load (Binary.Field.script z) (install b s)) := Rec.tail ..
  obtain ⟨h,w⟩ := Renew.release (by decide) p
  rw [age,steps_add]
  have u := Junction.Pad.charge (w:=z) (i:=0) (n:=22) ⟨by decide,h,w⟩
  rwa [Junction.Pad.total,Nat.zero_add] at u

theorem reach (z : List Bool) (b : Bool) (g : List Op) (s : Tape) :
    drop (steps (seed z b (program g s)) (date z.length g)) (site z.length g)=
      join (reached z b g) s := by
  obtain ⟨l,h,v⟩ := beginAt z b (program g s)
  rw [date,steps_add,steps_add _ _ 199]
  exact execute (by omega) (launch l h v)

theorem frame (z : List Bool) (b : Bool) (g u : List Op) (s : Tape)
    (j : Nat) (h : j<9) :
    let x := RingScan.row (seed z b (program (g++u) s))
    let t := date z.length g
    let n := site z.length g
    Rule30.run x t (↑t-↑(n+j:Nat))=(word (reached z b g)).testBit j := by
  have p := (Stage.unpack (reach z b g (program u s))).1 j h
  rw [←run_eq,atTime,Cascade.frame,Int.zero_add] at p
  dsimp only
  rw [(splitCode g u s).1]
  exact p

end Shade.Latch.Rotor
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
