import Rule30.DoubleRelayBobbinTrackLatchDuoTwinCode

/-! Both contacts are visible on one vertical line. A successful
contact launches the very same age-seven wave on either date. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (short)
open Center.Reverse renaming word → wrd
set_option Elab.async false

variable {x : Row} {A : Int} {a b c d : Bool}

namespace Loaded

theorem read (g : Loaded x A a b c d) (i : Bool) :
    run (trial x A i) 14 A=early a b i ∧
    run (trial x A i) 36 A=output a b c d i := by
  have h := tested a b c d i
  have f := ((g.level i).advance 14).sensor 16 (by decide)
  have l := ((g.level i).advance 36).sensor 38 (by decide)
  rw [show A-2-↑(14:Nat)+↑(16:Nat)=A by omega,h.1] at f
  rw [show A-2-↑(36:Nat)+↑(38:Nat)=A by omega,h.2.1] at l
  exact ⟨f,l⟩

theorem unedited (g : Loaded x A a b c d) :
    run x 16 A=(a && b) ∧ run x 38 A=((a && b) || (c && d)) := by
  have f := g.read false
  simp only [trial,Bool.false_eq_true,if_false,←run_add,early,output,
    Bool.not_false,Bool.and_true] at f
  exact f

theorem cleared (g : Loaded x A a b c d) :
    run (trial x A true) 14 A=false ∧ run (trial x A true) 36 A=(c && d) := by
  simpa only [early,output,Bool.not_true,Bool.and_false,Bool.false_or] using g.read true

theorem quick (g : Loaded x A a b c d) {i : Bool} (e : early a b i=true) :
    Wave (run (trial x A i) 14) (A+3) 7 := by
  have h := (tested a b c d i).2.2
  rw [if_pos e] at h
  have f := ((g.level i).advance 14).band (r:=phase 7) (by decide) (by decide) h
  rw [Wave,show center (A+3) 7=A-2-↑(14:Nat)+↑(16:Nat) by unfold center;omega]
  exact f

theorem slow (g : Loaded x A a b c d) {i : Bool} (e : early a b i=false)
    (k : output a b c d i=true) : Wave (run (trial x A i) 36) (A+3) 7 := by
  have h := (tested a b c d i).2.2
  rw [if_neg (by simp [e]),if_pos k] at h
  have f := ((g.level i).advance 36).band (r:=phase 7) (by decide) (by decide) h
  rw [Wave,show center (A+3) 7=A-2-↑(36:Nat)+↑(38:Nat) by unfold center;omega]
  exact f

theorem lock (g : Loaded x A a b c d) {i : Bool} (e : output a b c d i=false) :
    Beam.Lock (run (trial x A i) 16) (A+2) 6 := by
  have f : early a b i=false := (Bool.or_eq_false_iff.mp e).1
  have h := (tested a b c d i).2.2
  rw [if_neg (by simp [f]),if_neg (by simp [e])] at h
  have z := ((g.level i).advance 16).band (r:=18+39*6) (by decide) (by decide) h
  rw [Beam.Lock,show A+2-2=A-2-↑(16:Nat)+↑(18:Nat) by omega]
  exact z

end Loaded
end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
