import Rule30.CompassBellApertureLaunch
import Rule30.CompassBellApertureTrial

/-!
The two individual gate inputs each go low before the first genuine
mark. The penultimate pass is halfway between two source commands.
The alarm remains silent at both of these earlier contacts.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Generated.Probe
open List (replicate)

def contact (x : Row) (t : Nat) := (run x t 0, run x t 1)

private theorem compare {w : Tape} {k x m t : Nat} (a : Waiting 3 w k)
    (b : Matches (word 3 w k) m x) (h : 2≤m) (e : t=3*k) :
    contact (board 3 w) t=(x.testBit 0,x.testBit 1) := by
  rw [contact,e,(a.passes (by decide)).1]
  change (board 3 _ ↑(0:Nat),board 3 _ ↑(1:Nat))=_
  rw [upper,upper,b 0 (by omega),b 1 (by omega)]

private theorem stages (d : Nat) (v : Symbols) :
    let x := board 3 (Train.stream (slot d true v))
    contact x (30*d+18)=(true,false) ∧
      contact x (30*d+21)=(false,true) ∧ contact x (30*d+24)=(false,false) := by
  let u := Train.stream (slot d true v)
  have a : Matches (word 3 u (10*d+4)) 9 0x1e7 := (segments d true v).2
  have b : Matches (word 3 u (10*d+5)) 7 0x77 :=
    a.step (by decide) (by decide) (by decide +kernel)
  have c : Matches (word 3 u (10*d+6)) 6 0xd :=
    b.step (by decide) (by decide) (by decide +kernel)
  have e : Matches (word 3 u (10*d+7)) 5 0x12 :=
    c.step (by decide) (by decide) (by decide +kernel)
  have f : Matches (word 3 u (10*d+8)) 4 0x4 :=
    e.step (by decide) (by decide) (by decide +kernel)
  have h (k : Nat) (r : k≤8) : Waiting 3 u (10*d+k) :=
    fun j z => before d (true::v) j (by omega)
  exact ⟨compare (h 6 (by decide)) c (by decide) (by omega),
    compare (h 7 (by decide)) e (by decide) (by omega),
    compare (h 8 (by decide)) f (by decide) (by omega)⟩

theorem contacts (i : Nat) (v : Symbols) :
    let w := slot i true v
    let j := 5*w.length+5*i+9
    let x := code.row w
    contact x (6*j-6)=(true,false) ∧ contact x (6*j-3)=(false,true) ∧
      contact x (6*j)=(false,false) ∧
      pairAlarm.fires (run x (6*j+1)) ∧ ∀ t<6*j+1, ¬pairAlarm.fires (run x t) := by
  dsimp only
  have p := pair_timed (generated i v)
  refine ⟨?_,?_,?_,p⟩
  all_goals
    rw [code,Train.installed,show layout (slot i true v)=slot ((slot i true v).length+1+i) true v by
      unfold layout slot
      rw [←List.append_assoc,List.replicate_append_replicate]]
  · rw [show 6*(5*(slot i true v).length+5*i+9)-6=30*((slot i true v).length+1+i)+18 by omega]
    exact (stages _ _).1
  · rw [show 6*(5*(slot i true v).length+5*i+9)-3=30*((slot i true v).length+1+i)+21 by omega]
    exact (stages _ _).2.1
  rw [show 6*(5*(slot i true v).length+5*i+9)=30*((slot i true v).length+1+i)+24 by omega]
  exact (stages _ _).2.2

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Generated.Probe
