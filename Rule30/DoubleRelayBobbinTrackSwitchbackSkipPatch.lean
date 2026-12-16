import Rule30.DoubleRelayBobbinTrackSwitchbackSkipSteer

/-! A common eventually periodic west, a constant east, and the
first complete sensor pair after one fixed warm-up. -/
namespace Rule30.TrackChime.Switchback.Fork.Skip.Pilot
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}
open Rotor.Front.Pair.Compass
open Queue.Flare
open Quick.Seven.Library.Steer.Back (repair restore)
open DoubleRelay.Bobbin.Track (Quiet.Dock.west Quiet.Dock.solve Quiet.Beam.veto)
open Penta.Bridge (source rawBits raw q program)
variable {w : Waits}

def First (d : Bool) (x : Row) (t : Nat) (v : Bool) :=
  Heard d x t v ∧ ∀k z,k<t → ¬Heard d x k z

theorem first {v : Bool} (s : Sends w x v) (d : Bool) (t : Nat) (r : Bool) :
    First d x t r ↔ t=announced w 0 true v ∧ r=v := by
  have a := (s.2.2.2 d).1
  have p : announced w 0 true v < interval w 0 true v := by
    unfold interval announced;have := margin v;omega
  have h := (a _ v p).mpr ⟨rfl,rfl⟩
  constructor
  · rintro ⟨u,g⟩
    by_cases l : t<interval w 0 true v
    · exact (a _ _ l).mp u
    exact False.elim (g _ _ (by omega) h)
  rintro ⟨rfl,rfl⟩
  refine ⟨h,?_⟩
  intro k z l g
  have := ((a _ _ (by omega : k<_) ).mp g).1
  omega

/-- Neither the recognition rule nor its arm date (7163) consults
the generated bit, the initial tape or the appointment times. -/
theorem recognize (w : Waits) (b d : Bool) :
    ((∃t,First d (receiver w b) t false) ↔ Halts CTS.next CTS.halted (Penta.Bridge.initial b)) ∧
    ((∃t,First d (toggled w b) t false) ↔ ¬Halts CTS.next CTS.halted (Penta.Bridge.initial b)) := by
  obtain ⟨u,g,_⟩ := causal w b
  simp only [first u,first g,Penta.Bridge.halts]
  cases b <;> simp

theorem right (w : Waits) (b : Bool) (i : Int) (l : 1<i) : board w b i=false := by
  have g : rawBits b<2^(i+27).toNat :=
    Nat.lt_of_lt_of_le (show rawBits b<2^29 by cases b <;> decide +kernel)
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [board,load,if_neg (by omega),if_neg (by omega),Nat.testBit_lt_two_pow g]

theorem patch {k : Nat} (l : Loops w 0 k) :
    ∃s p,0<p ∧ s+p≤2^(2*(35494+total w 0 k))+1863 ∧
      ∀b,Birch.Exterior (board w b) s p ∧ ∀i,1<i → board w b i=false := by
  have r : Birch.Returns (view (board w false) (-1863)) 35494 (total w 0 k) :=
    recurring (x:=board w false) (t:=7163) (z:=-1862) (ready w false) l
  obtain ⟨s,p,d,f,g⟩ := r.exterior (positive l)
  refine ⟨s+1863,p,d,?_,?_⟩
  · rw [Nat.add_right_comm];exact Nat.add_le_add_right f 1863
  intro b
  refine ⟨?_,right w b⟩
  intro u
  have e := g u
  rw [view,view,show (-1863:Int)+(-1-↑(s+u+p))= -1-↑(s+1863+u+p) by omega,
    show (-1863:Int)+(-1-↑(s+u))= -1-↑(s+1863+u) by omega] at e
  cases b
  · exact e
  exact (shared w _ (Or.inl (by omega))).symm.trans (e.trans (shared w _ (Or.inl (by omega))))

end Rule30.TrackChime.Switchback.Fork.Skip.Pilot
