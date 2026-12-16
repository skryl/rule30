import Rule30.TrackBeaconCompare

/-! No periodic phase gate suffices, even with the full infinite
history on every moving site above a fixed cutoff. At a proposed
hit the test may inspect the entire row. All witnesses are valid
inputs of the same four-label counter program. -/
namespace Rule30.TrackBeacon.Residue
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin.Track
open Ruler (frame)
set_option Elab.async false

abbrev Stream := Nat → Nat → Bool
def trace (b : Int) (x : Row) : Stream := fun t j => frame x t (b+↑j)
def Test := Stream → Nat → Row → Prop
def Heard (b : Int) (m : Nat) (test : Test) (x : Row) :=
  ∃t,test (trace b x) (t%m) (frame x t)

structure Replayable (d : Scheme) : Prop where
  uniform : Uniform d
  returns : Returns d.origin

namespace Replayable
variable {d : Scheme} (a : Replayable d)

theorem beaconReady : Replayable Scheme.beacon := ⟨beacon,Returns.clock clock⟩

theorem spanReady : Replayable Scheme.twinSpan :=
  ⟨span,Returns.clock (TrackSignal.Span.clock Twin.Fixed.P)⟩

theorem standardReady : Replayable Scheme.twin := by
  refine ⟨standard,?_⟩
  apply Returns.blank (L:=(Queue.data Twin.Fixed.program).length+1)
  intro i hi
  apply HeadSplit.above
  omega

include a

theorem shadow (b : Int) {m : Nat} (h : 0<m) (T : Nat) :
    ∃x y D,T<x ∧ x<y ∧ T<D ∧ m∣D ∧
      ¬Stops ⟨0,x,x⟩ ∧ Stops ⟨0,y,x⟩ ∧
      trace b (seed d x x)=trace b (seed d y x) ∧
      frame (seed d x x) D=seed d y x := by
  obtain ⟨p,g,f⟩ := a.returns b
  obtain ⟨x,y,l,u,v,r⟩ := matchPhase a.uniform (Nat.mul_pos h g) T
  obtain ⟨k,e⟩ := offset (by omega) r
  let D := m*p*k
  have repeatAt : ∀i≥b,frame d.origin D i=d.origin i := by
    rw [show D=p*(m*k) by unfold D;rw [Nat.mul_comm m p,Nat.mul_assoc]]
    exact Returns.multiple f _
  have align : date d y x=date d x x+D := e
  refine ⟨x,y,D,l,u,by omega,⟨p*k,Nat.mul_assoc ..⟩,
    fun z => Nat.lt_irrefl _ ((exceeds ..).mp z),(exceeds ..).mpr u,?_,?_⟩
  · have rows : ∀i≥b,seed d y x i=seed d x x i := by
      intro i hi
      rw [installed,installed,align,Nat.add_comm _ D,Ruler.add]
      exact Ruler.same repeatAt _ i hi
    funext t j
    exact (Ruler.same rows t (b+↑j) (by omega)).symm
  rw [installed,installed,align,Ruler.add]

theorem impossible (b : Int) {m : Nat} (h : 0<m) (test : Test) :
    ¬∀x y,Heard b m test (seed d x y) ↔ Stops ⟨0,x,y⟩ := by
  intro e
  obtain ⟨x,y,_,_,_,_,⟨k,rfl⟩,no,yes,g,f⟩ := a.shadow b h 0
  obtain ⟨t,v⟩ := (e y x).mpr yes
  apply no
  apply (e x x).mp
  refine ⟨m*k+t,?_⟩
  rw [g,Nat.mul_add_mod_self_left,Ruler.add,f]
  exact v

theorem noStream (b : Int) (test : Stream → Prop) :
    ¬∀x y,test (trace b (seed d x y)) ↔ Stops ⟨0,x,y⟩ := by
  intro g
  obtain ⟨x,y,_,_,_,_,_,no,yes,s,_⟩ := a.shadow b (by decide : 0<1) 0
  exact no ((g x x).mp (by rw [s];exact (g y x).mpr yes))

end Replayable
end Rule30.TrackBeacon.Residue
