import Rule30.DrumPitchLogicIntakeRelay

/-! Transfer over an arbitrary number of dark slots. A write at the
first of four visits changes the returning bit and its parity but
preserves the other independent bit. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Relay
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

structure Leg (p : Delay.Schedule) (j i : Nat) : Prop where
  start : p.live j=true
  finish : p.live i=true
  lt : j<i
  quiet : ∀k,j<k → k<i → p.live k=false

variable {p : Delay.Schedule} {j k l i : Nat} {x : Row} {u : Data}

theorem Loaded.enter (h : Loaded p j x u) (a : p.live j=true) :
    film x (-1)=front u ∧ film x 2=rear u ∧ Penta.Tern.lamp (film x) 50=front u := by
  have d := h.next.2
  rw [a,(by decide : ∀w,Delay.visible true w=w)] at d
  exact ⟨d.1,d.2.1,(h.write a true).1⟩

theorem Loaded.follow (h : Loaded p j x u) (a : Leg p j i) :
    Loaded p i (stepBy x (54*(i-j))) (rotate u) := by
  have e := h.next.1.later (i-j-1)
  have l := a.lt
  rw [a.start,quiet_state (fun t w => a.quiet _ (by omega) (by omega)),
    ←stepBy_add,show j+1+(i-j-1)=i by omega,show 54+54*(i-j-1)=54*(i-j) by omega] at e
  exact e

def fromLamp (x : Row) (j i : Nat) (v : Bool) :=
  stepBy (Delay.revised x v) (3+54*(i-j-1))

theorem Loaded.first (h : Loaded p j x u) (a : Leg p j k) (v : Bool) :
    Loaded p k (fromLamp x j k v) (rotate (Delay.patch u v)) := by
  have e := (h.write a.start v).2.later (k-j-1)
  have l := a.lt
  rw [quiet_state (fun t w => a.quiet _ (by omega) (by omega)),
    ←stepBy_add,show j+1+(k-j-1)=k by omega] at e
  exact e

private theorem more {v : Bool} (h : Loaded p k (fromLamp x j k v) u)
    (a : Leg p k i) (l : j<k) :
    Loaded p i (fromLamp x j i v) (rotate u) := by
  have z := h.follow a
  have t := a.lt
  rw [fromLamp,←stepBy_add,show 3+54*(k-j-1)+54*(i-k)=3+54*(i-j-1) by omega] at z
  exact z

theorem Loaded.returned (h : Loaded p j x u)
    (a : Leg p j k) (b : Leg p k l) (c : Leg p l i) (v : Bool) :
    Loaded p k (fromLamp x j k v) (mk (rear u) (xor (rear u) v)) ∧
    Loaded p l (fromLamp x j l v) (mk (xor (rear u) v) v) ∧
    Loaded p i (fromLamp x j i v) (mk v (rear u)) := by
  have f := h.first a v
  have g := more f b a.lt
  have z := more g c (Nat.lt_trans a.lt b.lt)
  rw [cycle] at z
  rw [(by decide : ∀w r,rotate (Delay.patch w r)=mk (rear w) (xor (rear w) r)) u v] at f
  rw [(by decide : ∀w r,rotate (rotate (Delay.patch w r))=mk (xor (rear w) r) r) u v] at g
  exact ⟨f,g,z⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Relay
