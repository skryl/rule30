import Rule30.GridRevisitPhaseForkWakeSubtractDelay

/-!
A command receiver with a configurable short pad. For both possible
commands the pad exposes the same effective pair until the desired
front reaches the last six rays. Thus one western initializer supplies
the same independent operand for either command.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay
open HiddenTile (Strip tick)
open HiddenTile.Relay (put)
open HiddenFollow.Phase (eff)
open Ruler (frame)
open Arithmetic (Tape Agree)
open TrackSpool.Quotient.Delay
open LampStop.Octave.Half.Band (Idle)
open Loop (port due)
set_option maxHeartbeats 2500000

structure Pad where
  width : Nat
  seed : Nat
  wait : Nat

namespace Pad
variable (p : Pad)

def ray := port-↑p.width
def date (k : Nat) := due k+p.wait
def advance (b : Bool) : Nat → Nat
  | 0 => 2^p.width*Table.detail false b b + p.seed
  | t+1 => tick (advance b t)
def guide (t : Nat) := eff (p.advance false t)
def out (c : Bool) := p.advance c p.wait % 64
def Valid :=
  p.seed<2^p.width ∧
  ∀c,2*p.wait+6≤p.width+Table.size false c c ∧
    ∀i : Fin p.wait,eff (p.advance c i.val)=p.guide i.val
def target (v : Tape) : Tape := fun i =>
  if i<p.width then p.seed.testBit (p.width-1-i)
  else rewind p.guide p.wait v (i-p.width)
def pack (a n : Nat) (v : Tape) (x : Row) : Row := fun i =>
  if i< p.ray-↑n then false
  else if i<port then rewind idleClock (due a) (p.target v) (port-1-i).toNat
  else x i
def command (a n : Nat) (v : Tape) (k : Nat) (c : Bool) :=
  p.pack a n v (Loop.program k c 0)
def idle (a n : Nat) (v : Tape) (c : Bool) :=
  p.pack a n v (Loop.dormant c 0)
def index (a n m : Nat) := a+2^(p.width+n)*m

variable {x : Row} {j : Int} {a k n m t : Nat} {v : Tape} {c : Bool}

theorem known (h : Strip x j (p.width+Table.size false c c) (p.advance c 0)) (t : Nat) :
    Strip (frame x t) j (p.width+Table.size false c c-2*t) (p.advance c t) := by
  induction t with
  | zero => simpa only [Ruler.origin,Nat.mul_zero,Nat.sub_zero] using h
  | succ t ih =>
    rw [show p.width+Table.size false c c-2*(t+1)=p.width+Table.size false c c-2*t-2 by omega]
    exact ih.next

theorem fly (g : p.Valid)
    (h : Strip x j (p.width+Table.size false c c) (p.advance c 0)) :
    Idle p.guide x j p.wait ∧ Strip (frame x p.wait) j 6 (p.out c) := by
  obtain ⟨w,e⟩ := g.2 c
  refine ⟨?_,(p.known h _).trim (by omega) rfl⟩
  intro t l
  exact ⟨_,fun i r => p.known h t i (by omega),e ⟨t,l⟩⟩

theorem split (h : Agree (p.width+n) (Time.west x port) (p.target v)) :
    Strip x p.ray p.width p.seed ∧
    Agree n (Time.west x p.ray) (rewind p.guide p.wait v) := by
  constructor
  · intro i l
    have q := h (p.width-1-i) (by omega)
    rw [Time.west,target,if_pos (by omega),show p.width-1-(p.width-1-i)=i by omega,
      show port-1-↑(p.width-1-i:Nat)=p.ray+↑i by unfold ray;omega] at q
    exact q
  intro i l
  have q := h (p.width+i) (by omega)
  rw [Time.west,target,if_neg (by omega),Nat.add_sub_cancel_left,
    show port-1-↑(p.width+i:Nat)=p.ray-1-↑i by unfold ray;omega] at q
  exact q

theorem received (g : p.Valid) (h : Loop.Incoming x (p.index a n m) c 0)
    (z : Agree (p.width+n) (Time.west x port) (rewind idleClock (due a) (p.target v))) :
    let y := frame x (p.date (p.index a n m))
    Strip y p.ray 6 (p.out c) ∧ Agree n (Time.west y p.ray) v := by
  obtain ⟨s,e⟩ := p.split (delayed h z)
  have r := h.2.2
  rw [Nat.sub_zero] at r
  obtain ⟨w,f⟩ := p.fly (c:=c) g (HiddenTile.Pace.join s r g.1)
  dsimp only [date]
  rw [Ruler.add]
  exact ⟨f,arrive w e⟩

theorem packed (a n : Nat) (v : Tape) (x : Row) :
    Agree (p.width+n) (Time.west (p.pack a n v x) port)
      (rewind idleClock (due a) (p.target v)) := by
  intro i l
  rw [Time.west,pack,if_neg (by unfold ray;omega),if_pos (by omega),
    show (port-1-(port-1-↑i)).toNat=i by omega]

theorem east (a n : Nat) (v : Tape) (x : Row) (i : Int) (l : port≤i) :
    p.pack a n v x i=x i := by
  rw [pack,if_neg (by unfold ray;omega),if_neg (by omega)]

theorem ready (g : p.Valid) (a n m : Nat) (v : Tape) (c : Bool) :
    let k := p.index a n m
    let y := frame (p.command a n v k c) (p.date k)
    Strip y p.ray 6 (p.out c) ∧ Agree n (Time.west y p.ray) v :=
  p.received g ((Loop.incoming _ _ _).congr (p.east _ _ _ _)) (p.packed a n v _)

theorem release (a n k : Nat) (v : Tape) (c : Bool) :
    p.idle a n v c (query 0 (4*k))=true ∧
    put (p.idle a n v c) (query 0 (4*k)) false=p.command a n v k c := by
  have q : port≤query 0 (4*k) := by unfold query home port;omega
  obtain ⟨l,r⟩ := Loop.pin k c 0
  constructor
  · rw [idle,p.east a n v _ _ q,l]
  rw [command,←r,idle]
  funext i
  by_cases h : port≤i
  · rw [p.east a n v _ _ h,put,put,p.east a n v _ _ h]
  rw [put,if_neg (by omega),pack,pack,if_pos (by omega : i<port),if_pos (by omega : i<port)]

theorem outside (a n k : Nat) (v : Tape) (c : Bool) (i : Int)
    (h : i<p.ray-↑n ∨ home 0 1≤i ∧ i≠query 0 (4*k)) :
    p.command a n v k c i=if i<port then false else
      (record false).testBit ((i-3159).toNat%12226) := by
  rcases h with h|⟨h,b⟩
  · rw [command,pack,if_pos h,if_pos (by unfold ray at h;omega : i<port)]
  have w : port≤i := by unfold home at h;unfold port;omega
  rw [←(p.release a n k v c).2,put,if_neg b,idle,p.east _ _ _ _ _ w,
    Loop.background c 0 i (Or.inr h),if_neg (by unfold port at w;unfold Subtract.ray;omega),
    if_neg (by omega)]

end Pad
end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay
