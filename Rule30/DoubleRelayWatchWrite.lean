import Rule30.DoubleRelayWatchSwitch

/-!
Read the actual bits during the X arithmetic. A late change confined
to the forward cone of the Y decision reaches the common stationary
detector whenever it leaves the receiver armed.
-/
namespace Rule30.Two.Feedback.Five.Watch.Layout
open Recurrent

def land (c : Layout) (v : Row) (u : Nat) : Row :=
  fun j => run v (13*c.width-u) (j+c.station-9*↑c.width)

def relative (c : Layout) (v : Row) : Row := fun j => v (j+6*↑c.size)
def centerX (c : Layout) (v : Row) : Row := fun j => v (j+c.station)

variable {c : Layout} {a n : Nat} {q : Bool}

theorem written (fit : a<2^c.width) :
    let x := c.centerX (c.board a q 0)
    OutPort.opening x c.width=a ∧ x 0=q ∧
    c.land (c.board a q 0) 0 0=(q && decide (a=0)) ∧
    OutPort.closing x c.width+q.toNat=a+2^c.width*(c.land (c.board a q 0) 0 0).toNat := by
  have h : c.centerX (c.board a q 0)=c.packet a q := by
    funext i
    rw [centerX,board,rawZero,head,zero,Int.natCast_zero,Int.sub_zero,Int.add_sub_cancel]
  have f : c.land (c.board a q 0) 0=OutPort.front (c.packet a q) c.width := by
    funext j
    unfold land board
    rw [translate,rawZero,head,zero,OutPort.front]
    congr 1
    omega
  have r := OutPort.subtract (c.armed a q) fit
  rw [gate] at r
  simp only [h,f,gate]
  exact ⟨r.1,True.intro,r.2⟩

theorem writtenAt (fit : a<2^c.width) (n : Nat) :
    run (c.board a q n) (c.ticks n) c.station=q ∧
    run (c.board a q n) (c.ticks n+13*c.width) (c.station-9*↑c.width)=
      (q && decide (a=0)) := by
  have h := written (q:=q) fit
  rw [run_add,c.approach a q n n (Nat.le_refl _),Nat.sub_self]
  exact ⟨by simpa only [centerX,Int.zero_add] using h.2.1,
    by simpa only [land,Nat.sub_zero,Int.zero_add] using h.2.2.1⟩

theorem move (c : Layout) (a : Nat) (q : Bool) (t : Nat) (i : Int) :
    run (c.board a q c.limit) t (i+6*↑c.size)=run (c.core a q) t i := by
  rw [← shifted]
  change run (fun j => c.core a q (j-6*↑c.size)) t _=_
  rw [translate,Int.add_sub_cancel]

theorem shiftAt (c : Layout) : Receiver.site c.endTime+6*↑c.size=
    c.station-9*↑c.width := by
  rw [Receiver.site,c.parts.1,c.parts.2.1,size,Handoff.span,c.parts.2.2,station]
  omega

private theorem continuation {u : Nat} {v : Row} (p : u≤13*c.width)
    (quiet : ∀ i<c.station-u, v i=run (c.board a q 0) u i) :
    c.ticks c.limit+u≤13*c.rounds ∧
      ∀ i< -↑(c.ticks c.limit+u), c.relative v i=run (c.core a q) (c.ticks c.limit+u) i := by
  constructor
  · rw [total,c.parts.2.2];omega
  intro i hi
  rw [relative,quiet,← move]
  · rw [run_add,c.approach a q c.limit c.limit (Nat.le_refl _),Nat.sub_self]
  rw [total] at hi
  rw [size,Handoff.span,c.parts.2.2,station]
  omega

private theorem receiveAt (c : Layout) (u : Nat) (v : Row) :
    Receiver.focus c.endTime (run (c.relative v) (13*c.width-u))=c.land v u := by
  have k : c.relative v=fun i => v (i-(-(6*↑c.size))) := by
    funext i;rw [relative,Int.sub_neg]
  funext j
  unfold Receiver.focus land
  rw [k,translate]
  congr 1
  have d := c.shiftAt
  omega

private theorem rest {u : Nat} {v : Row} (p : u≤13*c.width)
    (r : Routing.Op.LeftEq (c.land v u) c.output) :
    device.Live (Handoff.arrival c.rounds (c.ticks c.limit+u) (c.relative v))
      (Handoff.endTape (Receiver.rounds c.endTime) device) (Receiver.result (c.land v u 0)) := by
  let y := run (c.relative v) (13*c.width-u)
  have f1 : Receiver.focus c.endTime y=c.land v u := c.receiveAt u v
  have r1 : Receiver.Ready y c.endTime device := by
    rw [Receiver.Ready,f1]
    exact r
  have a3 : Handoff.arrival (Receiver.rounds c.endTime) c.endTime y=
      Handoff.arrival c.rounds (c.ticks c.limit+u) (c.relative v) := by
    funext i
    unfold Handoff.arrival y
    rw [← run_add,← rounds,show 13*c.width-u+(13*c.rounds-c.endTime)=
        13*c.rounds-(c.ticks c.limit+u) by rw [stop,total,c.parts.2.2];omega]
  have h := Receiver.transfer r1
  have k := congrFun f1 0
  rw [Receiver.focus,Int.zero_add] at k
  rwa [a3,k] at h

private theorem unwrap (c : Layout) (v : Row) :
    Handoff.board (Receiver.rounds c.endTime) device (c.relative v)=v := by
  funext i
  change v (i-6*↑c.size+6*↑c.size)=v i
  rw [Int.sub_add_cancel]

theorem resumed {u : Nat} {v : Row} (fit : a<2^c.width) (p : u≤13*c.width)
    (quiet : ∀ i<c.station-u, v i=run (c.board a q 0) u i)
    (r : Routing.Op.LeftEq (c.land v u) c.output) (t : Nat) :
    detector.fires (run v t) ↔ u+t=c.date 0 ∧ c.land v u 0=true := by
  obtain ⟨a1,a2⟩ := continuation p quiet
  have b := Handoff.resumed (Handoff.guarded (Receiver.live (c.ready q fit).1))
    a1 a2 (rest p r) t
  have d (b : Bool) : device.action (Receiver.result b)=0 ↔ b=true := by cases b <;> decide +kernel
  have eq : Handoff.date (Receiver.rounds c.endTime) device=c.date c.limit := c.timed
  rw [unwrap,d,eq] at b
  rw [b]
  exact and_congr (by unfold date;rw [zero];omega) Iff.rfl

end Rule30.Two.Feedback.Five.Watch.Layout
