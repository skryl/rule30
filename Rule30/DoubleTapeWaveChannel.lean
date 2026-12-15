import Rule30.DoubleTapeWaveReceiver

/-! A common reference signal covers arbitrary operand and timing
choices within one budget. Up to the last tag bit the entire physical
observation is the same, even when the operand and date both change. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave
open Ruler
open Direction.Cascade (Armed)
set_option Elab.async false

def Enough (d b n : Nat) := 509*(Direction.Cascade.width b+505*n+1)+514≤d
def stages (d b n : Nat) := d+25-(Direction.Cascade.width b+505*n)
def finish (d : Nat) := 8*d+202
def mounted (x : Row) (n d : Nat) := shift x (8080*n-8*d)
def reference (d : Nat) := shift (frame (Direction.Cascade.profile 216) 7) (-8*d)

def Received (x : Row) (d : Nat) (q : Bool) :=
  First x 0 (finish d-10) q ∧ (∀ t<finish d, run x t 0=run (reference d) t 0) ∧
  run x (finish d) 0=q ∧ (accepted x ↔ q=true)

variable {x : Row} {b n m d k : Nat}

theorem Far.background (f : Far b n k) (h : Armed x (operand b) n m) (le : n≤m)
    (t : Nat) (ht : t<reply b n k) :
    run x t (post b n k)=
      run (frame (Direction.Cascade.profile (Direction.Cascade.anchor (505*n+1))) 7) t
        (post b n k) := by
  by_cases low : t<travel b n
  · have bound := f.2
    have upper := Direction.Cascade.seam.low (operand b) (505*n+1)
    apply light_cone
    intro i _ _
    rw [h.2 i (by omega),Direction.Cascade.quiet.lower _ _ _ (by omega)]
  let a := Direction.Cascade.anchor (505*n+1)
  let e := 505*n+1+Direction.Cascade.width b
  have time : 7+travel b n=8*e := by unfold e travel Direction.Cascade.clock;omega
  have edge : a-16*e=line b := by unfold a e Direction.Cascade.anchor line;omega
  rw [show t=travel b n+(t-travel b n) by omega,readLater,readLater,post,Int.add_sub_cancel,
    ←Ruler.add,time]
  unfold reply at ht
  apply light_cone
  intro i _ _
  have hi : i<line b := by unfold station at *;omega
  rw [march a e i (by omega),edge]
  exact armedProfile h le i hi

theorem Enough.far (e : Enough d b n) : Far b n (stages d b n) := by
  unfold Far post station line travel Direction.Cascade.clock Direction.Cascade.seam
    Direction.Cascade.syncBase Direction.Cascade.anchor operand stages
  rw [Direction.Cascade.digits.length]
  unfold Enough at e
  omega

theorem Enough.site (e : Enough d b n) : post b n (stages d b n)=8080*n-8*d := by
  unfold post station line travel Direction.Cascade.clock stages
  unfold Enough at e
  omega

theorem Enough.arrival (e : Enough d b n) : reply b n (stages d b n)=finish d := by
  unfold reply travel Direction.Cascade.clock stages finish
  unfold Enough at e
  omega

theorem Enough.receive (e : Enough d b n) (h : Armed x (operand b) n m) (le : n≤m) :
    Received (mounted x n d) d (decide (n=m ∧ b=0)) := by
  have first := (e.far.deliver h le).moved
  rw [e.site,e.arrival] at first
  have last := first.2.2
  rw [show finish d-10+10=finish d by unfold finish;omega] at last
  refine ⟨first,?_,last,first.accepts⟩
  intro t ht
  have eq := e.far.background h le t (by rw [e.arrival];exact ht)
  rw [e.site] at eq
  have align : shift (Direction.Cascade.profile (Direction.Cascade.anchor (505*n+1))) (8080*n)=
      Direction.Cascade.profile 216 := by
    funext j
    rw [shift,Direction.Cascade.profile,Direction.Cascade.profile,
      show j+8080*n-Direction.Cascade.anchor (505*n+1)=j-216 by unfold Direction.Cascade.anchor;omega]
  rw [mounted,readMoved,eq,reference,←align,move,readMoved,readFrame,readFrame,move,shift,
    show -8*(d:Int)-t+8080*n=8080*n-8*d-t by omega]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave
