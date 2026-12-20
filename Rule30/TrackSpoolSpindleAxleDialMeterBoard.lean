import Rule30.TrackSpoolSpindleAxleDialMeterWire

/-!
Any finite sequence of variable-latency parts can precede a meter.
Its output delay and its actual outgoing trit jointly select the
operation. The receiver installation uses only geometry and a fixed
initial phase.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter
open Ruler (frame background)
open Bank (Boot)
open Station (Beats)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300

def mount (x : Row) (T : Nat) (p : Program) : Row := fun i =>
  if i<port T then initial (port T) (lead++p) i else x i
def stop (T : Nat) (p : Program) := register T-↑(cells p)
def total (T : Nat) (b : Bool) (p : Program) := beginAt T+time p (key b)
def cap (p : Program) := p++[.op 0]
def board (x y : Row) (T : Nat) (p : Program) (a : Nat) :=
  install (mount x T (cap p)) y (stop T p) a

variable {x : Row} {T L : Nat} {b d : Bool} {p : Program}

theorem stockReady (x : Row) (T : Nat) (p : Program) :
    Tape (mount x T p) (port T) (lead++p) :=
  (Dial.stockReady _ _).copy (fun _ l => if_pos l)

theorem guard (h : Boot x T L b) (p : Program) : Holds (mount x T p) (port T) T := by
  have d := Bank.distances T 0
  have g := h.2.1
  have f := addPads (stockReady x T p) (by unfold port Bank.port;omega) (Bank.guard T) (by
    intro i l a
    rw [mount,if_neg (by omega)]
    exact h.1 i (by change i<Bank.fence T 0 at a;omega))
  refine ⟨by unfold Beats at g;omega,?_⟩
  intro m l i z
  exact Bank.steady f.stable.1 m i (by unfold port at *;unfold Bank.fence at d;omega)

theorem east (x : Row) (T : Nat) (p : Program) (t : Nat) :
    ∀i,port T≤i → frame (mount x T p) t i=frame x t i :=
  Ruler.same (fun _ l => if_neg (by omega)) t

theorem launch (h : Boot x T L b) (p : Program) :
    Start (frame (mount x T p) T) 0 (Ruler.pulse (!b))
      (pads (Bank.gap T 0)++(lead++p)) := by
  have v := (guard h p).keep (T/12) (by omega)
  rw [show 12*(T/12)=T by have := h.2.1;unfold Beats at this;omega] at v
  have r : port T+20*↑(Bank.gap T 0)=0 := by unfold port Bank.port;omega
  have g := addPads ((stockReady x T p).copy v) (by unfold port Bank.port;omega) (Bank.gap T 0) (by
    intro i l z
    rw [east _ _ _ _ _ l]
    have a := left h.2.2 i (by omega)
    rwa [view,Int.zero_add] at a)
  rw [r] at g
  refine ⟨g,?_⟩
  intro i l
  rw [east _ _ _ _ _ (by omega)]
  exact h.2.2.1.reg i l

theorem loaded (h : Boot x T L b) (p : Program) :
    Holds (mount x T p) (register T) (beginAt T) ∧
    Start (frame (mount x T p) (beginAt T)) (register T) (key b) p := by
  have l := launch h p
  have s := Start.skip (pads (Bank.gap T 0)) l
  have v := whole (pads (Bank.gap T 0)) l
  have z := padsScore (Bank.gap T 0) (Ruler.pulse (!b))
  have a : (0:Int)-↑(20*Bank.gap T 0:Nat)=port T := by unfold port Bank.port;omega
  rw [z.1,z.2.1,z.2.2,a] at s
  rw [z.1,z.2.1,a] at v
  have u := whole lead s
  have t := Start.skip lead s
  have t1 : time lead (Ruler.pulse (!b))=Bank.beginTime := by cases b <;> rfl
  have t2 : port T-↑(cells lead)=register T := by
    rw [show cells lead=652 by rfl]
    rfl
  rw [t1,t2,←Ruler.add] at u
  rw [t1,t2,←Ruler.add,←Ruler.add,show finish lead (Ruler.pulse (!b))=key b by
    cases b <;> rfl] at t
  exact ⟨(((guard h p).then v).part (by
    unfold port register Bank.register Bank.start;omega)).then u,t⟩

theorem head (x : Row) (T : Nat) (p : Program) :
    Border (mount x T (cap p)) (stop T p) := by
  have a := cut p (cut lead (stockReady x T (cap p)))
  rw [show port T-↑(cells lead)=register T from rfl] at a
  have c : Packet.Has (mount x T (cap p)) (stop T p-326) 326 (Weighted.code 0) := a.1
  intro i l
  have e := c (302+i) (by omega)
  have z : (Weighted.code 0).testBit (302+i)=(Weighted.seam 0).testBit i := by
    have q : ∀i : Fin 24,(Weighted.code 0).testBit (302+i.val)=(Weighted.seam 0).testBit i.val :=
      by decide +kernel
    exact q ⟨i,l⟩
  rw [z,show stop T p-326+↑(302+i:Nat)=stop T p-24+↑i by omega] at e
  exact e

theorem route (h : Boot x T L b) (g : finish p (key b)=Ruler.pulse (!d)) :
    Input (mount x T (cap p)) (stop T p) (total T b p) d := by
  obtain ⟨a,s⟩ := loaded h (cap p)
  have u := whole p s
  have v := Start.skip p s
  rw [g,←Ruler.add] at v
  exact ⟨(a.part (by unfold stop;omega)).then u,head _ _ _,v.reg⟩

theorem actual (h : Boot x T L b) (g : finish p (key b)=Ruler.pulse (!d))
    (y : Row) (a : Nat) : Test (board x y T p a) (stop T p) a (total T b p) d :=
  run (route h g) y a

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter
