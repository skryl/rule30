import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnStock

/-!
A later octet clock can be driven by a changed charge without
restarting the register. The physical checkpoint needs the actual
prior register cells and the new eastern deadline.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn
open Ruler (frame)
open Packet (Has)
open Guard.Octet (Data runReg)
open Zero (Pending)
set_option maxHeartbeats 1450000
set_option maxRecDepth 5000

def age (k : Nat) := 12+12288*k
def After (z : Row) (x y a : Bool) (k m : Nat) (v : Bool) :=
  ∀r,r≤m → Has (frame z (144+12288*r)) 4 5
    (Guard.Octet.output (signal x v m r) (!a) (value x y a (k+r)))

variable {z u : Row} {x y a v d : Bool} {j : Int} {k m n : Nat}

theorem later (h : At z j n v) (l : k≤n) : At (frame z (96*k)) j (n-k) v := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,Nat.sub_zero];exact h
  | succ k ih =>
    have r := ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega] at r
    rw [Nat.mul_succ,Ruler.add]
    exact r.next

theorem runAdd (b d : Bool) (q : Data) (k r : Nat) :
    runReg b d (runReg b d q k) r=runReg b d q (k+r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [runReg,ih,Nat.add_succ,runReg]

theorem Input.running (h : Input z x y a n v) (l : k≤n) :
    At (frame z (age k)) 201 (128*(n-k)) v ∧
      Has (frame (frame z (age k)) 102) 4 53
        (Guard.Octet.code (!x) (!a) (value x y a k)) := by
  obtain ⟨g,p⟩ := h.ready
  have q := later g (k:=128*k) (by omega)
  rw [←Ruler.add,show 12+96*(128*k)=age k by unfold age;omega,
    show 128*n-128*k=128*(n-k) by omega] at q
  have f := (Guard.Octet.start g).write (b:=!x) (d:=!a) (q:=register x y a) p l
  rw [←Ruler.add,←Ruler.add,show 12+(102+12288*k)=age k+102 by unfold age;omega,Ruler.add] at f
  exact ⟨q,f⟩

theorem Input.resume (h : Input z x y a n v) (l : k≤n)
    (e : Below u (frame z (age k)) 405) (p : Pending u 201 (wait (128*m) d) true) :
    After u x y a k m d := by
  obtain ⟨g,q⟩ := h.running l
  have f : At u 201 (128*m) d := by
    refine ⟨?_,p⟩
    intro i w
    rw [e _ (by omega)]
    exact g.1 i w
  have r : Has (frame u 102) 4 53 (Guard.Octet.code (!x) (!a) (value x y a k)) := by
    intro i w
    rw [q i w,frame,frame]
    symm
    exact light_cone (fun _ _ t=>e _ (by omega))
  intro s a'
  have z' := Guard.Octet.seen (b:=!x) (d:=!a) (q:=value x y a k) f r a'
  rw [value,runAdd] at z'
  exact z'

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn
