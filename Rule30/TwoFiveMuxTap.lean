import Rule30.TwoFiveMuxSeries

/-!
A finite prefix of the stationary mux followed by a five-state
program on a single physical trajectory. The last inverse write
at tick 11*n+6 is its input. The skip device tests the positive
polarity by the ordinary stationary alarm.
-/
namespace Rule30.Two.Feedback.Five.Mux
open Recurrent Routing.Op
open Meter (attach)

def dateIn (n : Nat) := 11*n+6
def base (n : Nat) := Receiver.site (dateIn n)+2
def core (n : Nat) (d : Device) (r : Row) :=
  attach (tape n (Receiver.arm (dateIn n) d)) r
def seed (n : Nat) (d : Device) (r : Row) : Row :=
  fun i => core n d r (i-base n)
def board (n : Nat) (d : Device) (r : Row) :=
  Receiver.board (dateIn n) d (seed n d r)

theorem pre (n : Nat) (d : Device) (r : Row) :
    LeftEq (core n d r) (tape n (Receiver.arm (dateIn n) d)) ∧
      Meter.Same (core n d r) r := ⟨fun _ hi => if_pos hi,fun _ hi => if_neg (by omega)⟩

theorem saved {k n : Nat} (d : Device) (r : Row) (h : k≤n) :
    run (seed n d r) (11*k+4) (base n)=(!output r k) ∧
    run (seed n d r) (11*k+5) (base n-1)=output r k ∧
    run (seed n d r) (11*k+6) (base n-2)=(!output r k) := by
  have p := pre n d r
  unfold seed
  rw [translate,translate,translate,Int.sub_self,
    show base n-1-base n= -1 by omega,show base n-2-base n= -2 by omega]
  exact writes p.1 p.2 h

theorem progress {k n : Nat} (d : Device) (r : Row) (h : k+6≤n) :
    (∃ j, k≤j ∧ j≤k+2 ∧ run (seed n d r) (11*j+5) (base n-1)=false) ∧
    (∃ j, k≤j ∧ j≤k+6 ∧ run (seed n d r) (11*j+5) (base n-1)=true) := by
  obtain ⟨⟨i,u,v,a⟩,⟨j,w,z,b⟩⟩ :=
    (Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm.mount.ready r (-9)).both k
  exact ⟨⟨i,u,v,(saved d r (k:=i) (by omega)).2.1.trans a⟩,
    ⟨j,w,z,(saved d r (k:=j) (by omega)).2.1.trans b⟩⟩

theorem contact (n : Nat) (d : Device) (r : Row) :
    Receiver.Ready (run (seed n d r) (dateIn n)) (dateIn n) d ∧
    run (seed n d r) (dateIn n) (Receiver.site (dateIn n))=(!output r n) := by
  have p := pre n d r
  have a := consume p.1 p.2
  have f : Receiver.focus (dateIn n) (run (seed n d r) (dateIn n))=
      stop.turn (run (core n d r) (11*n)) := by
    funext i
    unfold Receiver.focus seed
    rw [translate,Routing.Op.turn,← run_add]
    change run _ _ _=run _ _ (i+6-8)
    congr 1
    unfold base
    omega
  refine ⟨show LeftEq _ _ by rw [f];exact a.1,?_⟩
  have g := (congrFun f 0).trans a.2
  rwa [Receiver.focus,Int.zero_add] at g

theorem pulse (n : Nat) (d : Device) (r : Row) (t : Nat) :
    detector.fires (run (board n d r) t) ↔
      t=Receiver.date (dateIn n) d ∧ d.action (Receiver.result (!output r n))=0 := by
  rw [board,Receiver.pulse (contact n d r).1,(contact n d r).2]

theorem alarm (n : Nat) (r : Row) (t : Nat) :
    detector.fires (run (board n Device.skip r) t) ↔
      t=Receiver.date (dateIn n) Device.skip ∧ output r n=true := by
  rw [pulse]
  exact and_congr Iff.rfl (by cases output r n <;> decide)

theorem edited (n : Nat) (d : Device) (r : Row) (t : Nat) :
    let z := toggle (run (seed n d r) (dateIn n)) (Receiver.site (dateIn n))
    detector.fires (run (Receiver.board (dateIn n) d z) t) ↔
      dateIn n+t=Receiver.date (dateIn n) d ∧ d.action (Receiver.result (output r n))=0 := by
  have h := Receiver.edited (contact n d r).1 t
  rw [(contact n d r).2,Bool.not_not] at h
  exact h

end Rule30.Two.Feedback.Five.Mux
