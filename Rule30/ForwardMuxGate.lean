import Rule30.ForwardMuxRound

/-!
A second cut through the same four-phase orbit. L, R and Z are
simultaneously visible raw inputs of a multiplexer with one
inverted input. The raw accumulator D updates in place. Every
continuation above ray 48 is legal, including a single-site edit.
-/
namespace Rule30.ForwardMux
open RingScan
open ForwardWall (Through flipSite)

def Mux (x : Tape) := Through x (steps Phase.p0.stem.testBit 2860) 48
def control (x : Tape) := if x 50 then x 51 else !x 49

def upper := 2^49 ||| 2^50 ||| 2^51 ||| 2^52 ||| 2^53
def projected (i : Nat) :=
  let v := (packet (Phase.p0.raw i).testBit).frame
  v.word.seed .p0 v.scratch

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem table_frame : Equation 2860 upper Phase.p0.raw projected := by
  unfold Equation
  decide +kernel

variable {x y z : Tape} {j : Nat}

private theorem extract (e : ∀ j<54, upper.testBit j=true → x j=y j) :
    packet x=packet y := by
  simp only [packet,read,e 49 (by decide) (by decide),e 50 (by decide) (by decide),
    e 51 (by decide) (by decide),e 52 (by decide) (by decide),e 53 (by decide) (by decide)]

private theorem joined {w v : Word} {a b : Bool} (e : w=v) (f : a=b) :
    Packet.mk w a=Packet.mk v b := by rw [e,f]

theorem Anchor.frame (h : Anchor .p0 x) :
    packet (steps x 2860)=(packet x).frame := by
  let w := read x
  let s := x 52
  let u := (w.seed .p0 s).testBit
  have a := w.seed_ok .p0 s
  have z : packet u=packet x := by
    rw [packet,packet]
    exact joined a.2.2.2.1 a.2.2.2.2
  have r : packet (steps u 2860)=packet (projected (w.code s)).testBit := by
    apply extract
    exact fun _ e l => checked table_frame (by decide) a.1 e l
  have q : packet (projected (w.code s)).testBit=(packet u).frame := by
    have t := (packet u).frame.word.seed_ok .p0 (packet u).frame.scratch
    exact joined t.2.2.2.1 t.2.2.2.2
  have l : packet (steps x 2860)=packet (steps u 2860) :=
    extract (fun i r _ => h.canonical.time 2860 i (by omega))
  rw [l,r,q,z]

theorem Anchor.mux (h : Anchor .p0 x) : Mux (steps x 2860) := Through.time h _

theorem Mux.back (h : Mux x) : Anchor .p0 (passes x 2860) := by
  apply ForwardReach.backward (t:=2860)
  rw [cancel]
  exact h

theorem Mux.repeat (h : Mux x) : Mux (steps x 32768) := by
  have e := h.back.round.1.mux
  rwa [ForwardQuarter.commute,cancel] at e

theorem Mux.point (h : Mux x) : ForwardQuarter.Point x (ForwardQuarter.period 7) 53 := by
  have e := h.back.point.shift 2860
  rwa [cancel] at e

private theorem chosen {v : Packet} (a : packet y=v.frame)
    (b : packet z=v.cycle.frame) : z 53=(y 53 ^^ control y) := by
  change (packet z).word.second.right=
    ((packet y).word.second.right ^^ (packet y).word.mux)
  rw [a,b,v.mux]

theorem Mux.execute (h : Mux x) :
    steps x 32768 53=(x 53 ^^ control x) := by
  have a := h.back.frame
  have b := h.back.round.1.frame
  rw [ForwardQuarter.commute,cancel,h.back.round.2] at b
  rw [cancel] at a
  exact chosen a b

theorem Mux.edit (h : Mux x) (l : 49≤j) : Mux (flipSite x j) :=
  fun i s => (ForwardWall.earlier x (by omega : 48<j) i s).trans (h i s)

theorem Mux.sensitive (h : Mux x) :
    let y := steps x 32768 53
    steps (flipSite x 49) 32768 53=(y ^^ !x 50) ∧
    steps (flipSite x 51) 32768 53=(y ^^ x 50) ∧
    steps (flipSite x 50) 32768 53=(y ^^ (x 49 == x 51)) := by
  dsimp only
  rw [(h.edit (show 49≤49 by decide)).execute,(h.edit (show 49≤51 by decide)).execute,
    (h.edit (show 49≤50 by decide)).execute,h.execute]
  simp only [control,flipSite]
  cases x 49 <;> cases x 50 <;> cases x 51 <;> cases x 53 <;> decide

end Rule30.ForwardMux
