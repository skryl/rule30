import Rule30.QueueDialGaugeWest

/-! A sweep walks a unary gauge at one cell per tick. Successive widths depend only on how many symbols have been handled at that end. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gauge
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Cursor (seek)
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
def laps (width : Nat) : Nat → Nat → Prop
  | 0,t => t=0
  | n+1,t => ∃u d,Swing.home (-↑width) u ∧ laps width n d ∧ t=u+d

def grow (width : Nat) :=
  (Swing.walk 1 (Swing.walk 2 (Swing.walk 2 (Swing.walk 2 width width) width) width) width).toNat

theorem measured (width n t : Nat) : laps width n t ↔ t=width*n := by
  induction n generalizing t with
  | zero => simp [laps]
  | succ n ih =>
    have e (u : Nat) : Swing.home (-↑width) u ↔ u=width := by
      have g := Swing.clear 0 width u
      rw [Swing.offset] at g
      simpa using g
    rw [laps,Nat.mul_succ,Nat.add_comm]
    constructor
    · rintro ⟨u,d,h,g,rfl⟩
      rw [(e _).mp h,(ih _).mp g]
    exact fun f => ⟨_,_,(e _).mpr rfl,(ih _).mpr rfl,f⟩

theorem growth (width : Nat) : grow width=width*8 := by
  simp only [grow,Swing.moves];omega

def push (rear : Nat) : Word → Nat → Nat → Prop
  | [],t,r => t=0 ∧ r=rear
  | b::v,t,r => ∃u d,laps rear (4+2*b.toNat) u ∧ push (grow rear) v d r ∧ t=u+d

def boot (scale : Nat) (w : Word) (t h r : Nat) :=
  ∃u d,laps scale 2 u ∧ push scale w d r ∧ t=u+d ∧ h=scale

theorem pushed (j : Nat) (w : Word) (t r : Nat) :
    push (2^j) w t r ↔ t=2^j*body w ∧ r=2^(j+3*w.length) := by
  induction w generalizing j t with
  | nil => simp [push,body]
  | cons b v ih =>
    have e : grow (2^j)=2^(j+3) := by rw [growth,Nat.pow_add _ j 3]
    have f : 2^j*(8*body v)=2^(j+3)*body v := by rw [Nat.pow_add _ j 3,Nat.mul_assoc]
    rw [push,e,List.length_cons,Nat.mul_succ 3,
      show j+(3*v.length+3)=j+3+3*v.length by omega,body,Nat.mul_add (2^j),f]
    constructor
    · rintro ⟨u,d,g,h,rfl⟩
      obtain ⟨l,rfl⟩ := (ih ..).mp h
      exact ⟨by rw [(measured ..).mp g,l],rfl⟩
    rintro ⟨l,rfl⟩
    exact ⟨_,_,(measured ..).mpr rfl,(ih ..).mpr ⟨rfl,rfl⟩,l⟩

theorem loaded (j : Nat) (w : Word) (t h r : Nat) :
    boot (2^j) w t h r ↔ t=release j w ∧ h=2^j ∧ r=2^(j+3*w.length) := by
  rw [release,Nat.mul_add,Nat.add_comm]
  constructor
  · rintro ⟨u,d,g,y,rfl,rfl⟩
    obtain ⟨l,rfl⟩ := (pushed ..).mp y
    exact ⟨by rw [(measured ..).mp g,l],rfl,rfl⟩
  rintro ⟨e,rfl,rfl⟩
  exact ⟨_,_,(measured ..).mpr rfl,(pushed ..).mpr ⟨rfl,rfl⟩,e,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gauge
