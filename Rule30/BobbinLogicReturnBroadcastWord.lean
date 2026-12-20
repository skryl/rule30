import Rule30.BobbinLogicReturnBroadcast

/-! The three-way receiver prints arbitrary whole words. It can
sit on either side of a sender. The same six sweeps also suffice
for a line of any number of independent receivers. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Broadcast
open Drift (Sends flat)
open Race.Exchange (incoming outgoing)
set_option Elab.async false

def listen (f : Mode → Tape) :=
  (f .idle).flatMap (packet .idle) ++
  (f .east).flatMap (packet .east) ++
  (f .west).flatMap (packet .west)

theorem bank (b t : Mode) (w : Tape) :
    Sends (path t) (w.flatMap (packet b)) (path t) (if b=t then w else []) := by
  by_cases e : b=t
  · rw [if_pos e]
    have h (i : Digit) : Sends (path t) (packet b i) (path t) [i] := by
      simpa [result,e] using check b t i
    simpa using Race.encode (u:=fun i => [i]) h w
  rw [if_neg e]
  exact Race.erased (fun i => by simpa [result,e] using check b t i) w

theorem receive (f : Mode → Tape) (t : Mode) :
    Sends (path t) (listen f) (path t) (f t) := by
  have h := ((bank .idle t (f .idle)).join (bank .east t (f .east))).join
    (bank .west t (f .west))
  cases t <;> simpa [listen] using h

theorem line (fs : List (Mode → Tape)) (t : Mode) :
    Sends (path t) (fs.flatMap listen) (path t) (fs.flatMap fun f => f t) := by
  induction fs with
  | nil => exact Sends.empty _
  | cons f fs ih => exact (receive f t).join ih

def start (l : List (Mode → Tape)) (w : Tape) (r : List (Mode → Tape)) : State :=
  ⟨4,l.flatMap listen++w++r.flatMap listen⟩

theorem sendBit (l r : List (Mode → Tape)) (b : Bool) (w : Tape) :
    turns (start l (Race.Exchange.transmit b w) r) 6 =
      ⟨4,(l.flatMap fun f => f (if b then .east else .idle)) ++ w ++
         (r.flatMap fun f => f (if b then .west else .idle))⟩ := by
  cases b
  · exact Race.Exchange.finish
      (((line l .idle).join (Race.Exchange.silence w)).join (line r .idle)) rfl rfl
  exact Race.Exchange.finish
    (((line l .east).join (Race.Exchange.pulse w)).join (line r .west)) rfl rfl

def extra : Mode → Tape
  | .idle => flat 23
  | .east => Race.Merge.tail
  | .west => Race.Merge.tail.tail++[4]

def wave (t : Mode) := path t++extra t

def delay (f : Mode → Tape) :=
  listen fun t => Drift.convert (extra t) (extra t) (f t)

theorem later (f : Mode → Tape) (t : Mode) :
    Sends (wave t) (delay f) (wave t) (f t) :=
  Sends.thenRun (receive _ _) (Drift.realizes (extra t) (extra t) _ rfl)

def scale : Mode → Nat
  | .idle => 1
  | _ => 2

theorem store (x : Nat) (t : Mode) :
    Sends (wave t) (Reel.ticks 1 x) (wave t) (Reel.ticks 1 (scale t*x)) := by
  cases t with
  | idle => rw [scale,Nat.one_mul];exact Race.Merge.retain _
  | east => exact Race.Merge.charge false _
  | west => exact Race.Merge.charge true _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Broadcast
