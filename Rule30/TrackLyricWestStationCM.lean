import Rule30.TrackLyricWestStationRun

/-! Both eight-phase compilers with the same stationary reader.
The strobe correction and the sample dates depend on the compiled
table. For either fixed interpreter they are independent of the
source CM2 table, initial label and counters. -/
namespace Rule30.TrackLyric.West.Station
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1400

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    let w := Fixed.input (Two.CM.program p) (Two.CM.start p s)
    reports Fixed.source (Fixed.encoding.row w) ↔ Two.CM.Terminates p s :=
  (all Fixed.source _).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twin (p : Two.CM.Table) (s : Two.CM.State) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    reports Twin.Fixed.program x ↔ Two.CM.Terminates p s :=
  (all Twin.Fixed.program _).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem speed (p : CTS.Program) (i : Nat) : time p i<2*(period p*2^i) := by
  let a := Queue.panel p
  have g := (a.e.bounds (a.i+i)).2
  rw [HeadContact.Train.spacing,Nat.pow_add 2 a.i,←Nat.mul_assoc a.e.period] at g
  have b : time p i=a.e.distance (a.i+i) := by
    have u := (timing p i).1
    change a.e.site-↑(a.e.distance (a.i+i))+↑(time p i)=0 at u
    have : a.e.site=0 := rfl
    omega
  rw [b]
  exact g

theorem observedBy (p : CTS.Program) (w : List Bool) (k : Nat) :
    (∃t,t<8*period p*8^k ∧ alarm p (trace p w) t) ∨ line p w k≠[] := by
  by_cases h : line p w k=[]
  · obtain ⟨j,l,b,d⟩ := first ((byCommand p w k).mpr h)
    refine .inl ⟨time p (3*j+2),?_,j,rfl,b,d⟩
    have u := speed p (3*j+2)
    rw [Nat.pow_add,Nat.pow_mul,show 2^3=8 by rfl,show 2^2=4 by rfl,
      ←Nat.mul_assoc (period p)] at u
    rw [Nat.mul_assoc 8]
    have m := Nat.mul_le_mul_left (period p) (Nat.pow_le_pow_right (by decide : 0<8) l)
    omega
  exact .inr h

end Rule30.TrackLyric.West.Station
