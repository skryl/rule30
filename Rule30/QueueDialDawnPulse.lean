import Rule30.QueueDialDawnStart

/-! The two plateaus start at four and six laps. Both remain in the same block, with room for a delay growing in the command number. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

def lapsAt (b : Bool) := if b then 6 else 4
def listen (x : Nat → Bool) (t h : Nat) (e : Bool) (u : Nat) := x (t+h*lapsAt e+u)

variable (p : CTS.Program) (w : Word) (n d : Nat)

theorem slack : n+28<front w n := by
  have a : n+28≤rank w n := by unfold rank base;omega
  exact Nat.lt_of_le_of_lt a Nat.lt_two_pow_self

theorem inside (l : n<d) : mark p w n d+front w n*7<block (pad p w) (d+1) := by
  let a := 3*(flow p w n).length
  have m : body (veil (mask w) n (flow p w n))+2+7<2^(a+4) := by
    have h : body (veil (mask w) n (flow p w n))<2^a := by
      have z := bounded (veil (mask w) n (flow p w n));rw [length] at z;exact z
    have g := Nat.two_pow_pos a
    rw [Nat.pow_add];omega
  have e := Nat.pow_le_pow_right (by decide : 0<2) (budget p w n d l)
  rw [Nat.pow_add] at e
  have f := Nat.mul_lt_mul_of_pos_left m (Nat.two_pow_pos (rank w n))
  rw [Nat.mul_add] at f
  unfold a at f
  have b := doubled (pad p w) d
  unfold mark age release front block Penta.Path.begin at *
  omega

theorem window (l : n<d) (e : Bool) (u : Nat) (hu : u≤n+28) :
    mark p w n d+front w n*lapsAt e+u < block (pad p w) (d+1) := by
  have a := inside p w n d l
  have g := slack w n
  cases e <;> simp only [lapsAt,Bool.false_eq_true,if_false,if_true] <;> omega

def factor (b e : Bool) (v : Word) := 5+b.toNat+e.toNat+4*body v

theorem measured (b : Bool) (v : Word) (g : mask w=false) (y : flow p w n=b::v) (e : Bool) :
    age p w n+front w n*lapsAt e=2^(rank w n+1)*factor b e v := by
  rw [age,g,zeroVeil,release,y,body,doubles,front,
    Nat.mul_comm 2 (2^rank w n),Nat.mul_assoc,←Nat.mul_add]
  congr 1
  cases e <;> simp [lapsAt,factor] <;> omega

theorem parity (b e : Bool) (v : Word) :
    decide (factor b e v%2=1)=(b==e) := by
  cases b <;> cases e <;> simp [factor] <;> omega

theorem balanced (u : Nat) (l : 2*u+12<d) :
    (clock w).row u (-↑d)=(clock w).row u (-↑d+12) := by
  rw [Clock.row,show (clock w).P=1 from rfl,Nat.one_mul]
  change frame (initial w) u _=frame (initial w) u _
  rw [boundary _ _ (western w) _ _ (by omega),boundary _ _ (western w) _ _ (by omega),
    Int.sub_zero,Int.sub_zero,cycles,cycles]
  congr 1;apply Fin.ext;simp only [phase];omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
