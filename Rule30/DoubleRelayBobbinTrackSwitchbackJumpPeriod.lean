import Rule30.DoubleRelayBobbinTrackSwitchbackJumpPilot
import Rule30.DoubleRelayBobbinTrackSwitchbackSkipPatch

/-! The firmware repeats physically even though the executed
subsequence can keep depending on the cell read in each question. -/
namespace Rule30.TrackChime.Switchback.Fork.Jump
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

variable {w : Program} {k j : Nat}

theorem returns {t : Nat} {z : Int} (a : Open w j (view (run x t) z) b)
    (h : Loops w j k) :
    Birch.Returns (view x (z-1)) (t+entry b) (45870*k) := by
  have l : Loops w (j+1) k := ⟨h.1,fun n g=>h.2 n (by omega)⟩
  have s := written a
  obtain ⟨r,_,q⟩ := cycles s (by
    cases choice w j (view (run x t) z) b <;> unfold StateOK <;> decide) k
  unfold Placed at s q
  rw [repeating l] at q
  intro u g
  have e := (q.base (u-1) (by omega)).trans (s.base (u-1) (by omega)).symm
  simp only [Fir.view_run,view,←run_add] at e ⊢
  rw [show z-1+u=z+(u-1) by omega]
  exact e

theorem exterior (h : Loops w j k) (b : Bool) :
    ∃s p,0<p ∧ s+p≤2^(2*(entry b+45870*k))+1 ∧
      ∀y,Open w j y b → Birch.Exterior y s p := by
  let row := install w j b (fun _=>false)
  have a : Open w j row b := ready w j b _
  have r : Birch.Returns (view row (-1)) (entry b) (45870*k) := by
    have e : view (run row 0) 0=row := by funext i;rw [view,Int.zero_add];rfl
    rw [←e] at a
    simpa using returns a h
  obtain ⟨s,p,d,f,g⟩ := r.exterior (by have := h.1;omega)
  refine ⟨s+1,p,d,?_,?_⟩
  · rw [Nat.add_right_comm];exact Nat.add_le_add_right f 1
  intro y v u
  have e := g u
  rw [view,view,show (-1:Int)+(-1-↑(s+u+p))= -1-↑(s+1+u+p) by omega,
    show (-1:Int)+(-1-↑(s+u))= -1-↑(s+1+u) by omega] at e
  have := (layout b).1
  exact (shared v a (by omega)).trans (e.trans (shared a v (by omega)))

namespace Pilot

theorem right (w : Program) (b : Bool) (i : Int) (l : 1<i) : board w b i=false := by
  rw [own w b i (by omega),Skip.Pilot.right _ _ _ l]

theorem patch (l : Loops w 0 k) :
    ∃s p,0<p ∧ s+p≤2^(2*(40037+45870*k))+1863 ∧
      ∀b,Birch.Exterior (board w b) s p ∧ ∀i,1<i → board w b i=false := by
  have r : Birch.Returns (view (board w false) (-1863)) 40037 (45870*k) :=
    by
      have a := returns (x:=board w false) (t:=7163) (z:=-1862) (b:=true)
        (w:=w) (j:=0) (ready w false) l
      rwa [show (-1862:Int)-1= -1863 by decide,show 7163+entry true=40037 by decide] at a
  obtain ⟨s,p,d,f,g⟩ := r.exterior (by have := l.1;omega)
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

end Pilot
end Rule30.TrackChime.Switchback.Fork.Jump
