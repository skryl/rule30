import Rule30.TwoReachEastWrite

/-!
A one-site change in the eastern register remains observable
indefinitely at a site further inwards. The stock five-state
packet and its all-tick western half-line are unaffected.
-/
namespace Rule30.Two.Reach.East
open Recurrent (frame frame_add frame_zero)
open Routing.Op (LeftEq)
open Feedback.Five
open Packet

structure Shield (x : Row) (s : State) : Prop where
  west : LeftEq x rotations.tape
  wide : Has x 0 11 (Monitor.Wide.word false s)

variable {x y : Row} {s : State} {q : Dial.Phase}

theorem Shield.held (h : Shield x s) : Held x (slot false Dwell.profile) s :=
  ⟨h.west.trans (Dwell.hold 1).symm,
    h.wide.replace (by decide) (Monitor.Wide.low_bits false s)⟩

theorem Shield.advance (h : Shield x s) : Shield (frame x 3) (act false s) :=
  ⟨Stock.invariant h.west 3,Monitor.Wide.advance h.held h.wide⟩

theorem Shield.pair (u : Shield x s) (v : Shield y s) (k : Nat) :
    ∃ r, Shield (frame x (3*k)) r ∧ Shield (frame y (3*k)) r := by
  induction k with
  | zero => rw [Nat.mul_zero,frame_zero,frame_zero];exact ⟨_,u,v⟩
  | succ k ih =>
    obtain ⟨r,a,b⟩ := ih
    rw [Nat.mul_succ,frame_add,frame_add]
    exact ⟨_,a.advance,b.advance⟩

theorem Shield.hidden (u : Shield x s) (v : Shield y s) (t : Nat) (i : Int) (l : i<9) :
    run x t (i-↑(6*t/13))=run y t (i-↑(6*t/13)) := by
  obtain ⟨r,a,b⟩ := u.pair v (t/39)
  have eq (j : Int) (h : j<11) : frame x (3*(t/39)) j=frame y (3*(t/39)) j := by
    by_cases f : j<0
    · exact (a.west _ f).trans (b.west _ f).symm
    have g := (a.wide j.toNat (by omega)).symm.trans (b.wide j.toNat (by omega))
    rwa [show (0:Int)+↑j.toNat=j by omega] at g
  have z := Monitor.Wide.forced a.held a.wide eq (t%39) (by omega)
    (i-↑(6*(t%39)/13)) (by omega)
  rw [← Monitor.shifted,← Monitor.shifted,show 39*(t/39)+t%39=t by omega] at z
  exact z

theorem Dial.Ready.shield (h : Dial.Ready x q) : Shield x 0 :=
  ⟨h.west,h.east.replace (by decide) (Dial.guard q).1⟩

theorem Dial.Ready.written_shield (h : Dial.Ready x q) (c : Bool) : Shield (Dial.write x c) 0 := by
  constructor
  · intro i g
    rw [Dial.write,if_neg (by omega)]
    exact h.west i g
  intro i l
  rw [Dial.write,if_neg (by omega)]
  exact h.shield.wide i l

theorem hidden (n m t : Nat) (i : Int) (l : i<9) :
    run (counter n) t (i-↑(6*t/13))=run (counter m) t (i-↑(6*t/13)) :=
  (ready n).shield.hidden (ready m).shield t i l

namespace Dial

theorem Ready.read_later (h : Ready x q) (c : Bool) (table : Fin 16) (n : Nat) :
    run (write x c) (390+195*n) (↑(tap table)-(180+90*(n:Int)))=
      table.val.testBit (update q c+2+phase n).val := by
  have v := ((h.rejoin c).advance n).flag table
  rw [← frame_add,frame,show 13*(30+15*n)=390+195*n by omega,
    show 6*↑(30+15*n:Nat)=180+90*(n:Int) by omega] at v
  exact v

/-- At every later cycle with a restored word, the same inward
site witnesses the control exactly on the joint-high input. -/
theorem Ready.sensitivity (h : Ready x q) (n : Nat) :
    run (write x false) (390+195*n) (505-(180+90*(n:Int)))≠
    run (write x true) (390+195*n) (505-(180+90*(n:Int))) ↔ q=3 := by
  have eq (c : Bool) :
      run (write x c) (390+195*n) (505-(180+90*(n:Int)))=
        (9:Nat).testBit (update q c+2+phase n).val :=
    h.read_later c 9 n
  rw [eq,eq]
  exact (show ∀ u r : Phase, (9:Nat).testBit (update u false+2+r).val≠
      (9:Nat).testBit (update u true+2+r).val ↔ u=3 by decide +kernel) q (phase n)

end Dial
end Rule30.Two.Reach.East
