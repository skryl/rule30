import Rule30.DoubleTapeThreeGlideLoad

/-!
Run any five-state packet device between two stationary trit readings.
A short padding rotation is undone by the programmable decoder, then
an extended key compensates all westward displacement. No merge into
a single guard bit is needed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open Two.Feedback Control Routing.Op
open Five (Device)
set_option Elab.async false

structure Loop where
  device : Device
  decode : Cards.Decoder

namespace Loop

private def plans (s : Five.State) : Dense.Steps :=
  [[(10,"33313")],[(9,"13333")],[(8,"13333")],[(8,"13333")],[(10,"31333")]][s.val]!

private theorem ok (s : Five.State) :
    Five.check (s+1) [140453] (plans s) 8 (Five.packet s)=true := by
  decide +revert +kernel

def clock : Device where
  tape := [140453]
  action s := s+1
  safe := by decide +kernel
  run := fun {_ _ s} h => Five.run_all (qs:=[140453]) (ps:=plans s) (s:=s+1)
    (by decide +kernel) h.base h.data (ok s)

def rim : Nat → Device
  | 0 => Device.skip
  | n+1 => (rim n).seq clock

def back : Nat → Five.State → Five.State
  | 0,s => s
  | n+1,s => back n (s-1)

theorem rim_cost (n : Nat) : (rim n).cost=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rim,Device.cost_seq,ih];rfl

theorem rim_back (n : Nat) (s : Five.State) : back n ((rim n).action s)=s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have cancel (z : Five.State) : clock.action z-1=z := by decide +revert +kernel
    rw [rim,Device.apply_seq,back,cancel,ih]

def previous (q : State) := Three.next 0 (Three.next 0 q)

theorem prev (q : State) : Three.next 0 (previous q)=q := by decide +revert +kernel

def blocks (p : Loop) := (p.device.cost-54+100)/101
def pad (p : Loop) := 54+101*p.blocks-p.device.cost
def legs (p : Loop) := 4+6*p.blocks
def period (p : Loop) := 5758+7373*p.blocks
def padded (p : Loop) := p.device.seq (rim p.pad)
def route (p : Loop) : Cards.Decoder := fun s => previous (p.decode (back p.pad s))
def next (p : Loop) (q : State) := p.decode (p.device.action (Cards.label q))
def after (p : Loop) (x : Row) := Recurrent.frame (Cards.port x 3) p.device.cost
def rest (p : Loop) (y : Row) := Cards.route p.route (Glide.make p.legs 0 y)
def make (p : Loop) (y : Row) := Cards.unpack (Dense.load p.padded.tape (p.rest y))

theorem lengths (p : Loop) :
    p.pad≤100 ∧ p.padded.cost=54+101*p.blocks ∧
    612+13*p.padded.cost+(404+Glide.drift p.legs)=p.period ∧
    692+19*p.padded.cost+(404+Glide.span p.legs)=p.period := by
  unfold padded
  rw [Device.cost_seq,rim_cost,pad,Glide.drift,Glide.span,legs,period,blocks]
  omega

variable {p : Loop} {x y : Row} {q : State} {n : Nat}

theorem preserve (p : Loop) (a : Pins x n y) :
    Pins (p.make x) (p.period+n) (p.make y) := by
  have eq := p.lengths.2.2.2
  rw [show p.period+n=
    57+(19*p.padded.tape.length+(635+(404+Glide.span p.legs+n))) by
    unfold Device.cost at eq;omega]
  exact Cards.unpack.pins (Dense.pins p.padded.safe
    (Cards.route.pins p.route (Glide.make.pins p.legs 0 a)))

theorem released (l : Down x (p.make y)) (h : Mode x q) :
    p.device.Live (Cards.port x 3) (Dense.load (rim p.pad).tape (p.rest y)) (Cards.label q) := by
  have a := Cards.release (y:=Dense.load p.padded.tape (p.rest y)) l h
  exact (Device.Live.split (d:=p.device) (e:=rim p.pad) a).1

structure Trace (p : Loop) (x : Row) (q : State) : Prop where
  trit : Mode x q
  entered : Rule30.Packet.Has (Cards.port x 3) 0 8 (Five.packet (Cards.label q))
  answer : Rule30.Packet.Has (p.after x) 0 8 (Five.packet (p.device.action (Cards.label q)))
  output : Mode (run x p.period) (p.next q)

theorem send (l : Down x (p.make y)) (h : Mode x q) :
    p.Trace x q ∧ Down (run x p.period) y ∧ Mode (run x p.period) (p.next q) := by
  have a := Cards.circuit (f:=p.route) (y:=Glide.make p.legs 0 y) p.padded l h
  have g := Glide.send (n:=p.legs) (k:=0) (y:=y) a.1 a.2
  dsimp only at g
  rw [Five.Guarded.after_after,p.lengths.2.2.1,p.lengths.2.2.2,←Cards.run_after,
    route,padded,Device.apply_seq,rim_back,prev] at g
  have r := p.released l h
  exact ⟨⟨h,r.data,(p.device.run r).data,g.2⟩,g⟩

end Loop
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
