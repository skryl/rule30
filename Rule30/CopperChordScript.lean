import Rule30.CopperTrillResult
import Rule30.PacketSpatialEncode

/-! One periodically repeated script with two possible startup polarities. Site 2 is the data pin, site 1 returns the calibration bit. -/
namespace Rule30.Copper.Chord
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Same)
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Flare.Focus.Path (state live)
open Binary (age elapsed)
open Diagonal.Packets.Spatial (Determined)


set_option Elab.async false

def initial (b c : Bool) : Register := ⟨!b,true,c⟩
def badge (b c : Bool) : Token :=
  if c then (if b then second else Carillon.Token.first) else if b then clear else hot

def cycle := 40
def pace := period*cycle
def reset (c : Bool) := if c then 15 else 5

def swap (c : Bool) (s : Token) :=
  if s=hot then badge true c else if s=badge true c then hot else s

def act (i : Nat) (s : Token) :=
  if i%40=5 ∨ i%40=6 then swap false s
  else if i%40=15 ∨ i%40=16 then swap true s else s

def program : Program := fun i => Carillon.result (act i)
def start (b c : Bool) (e : Row) := install program (initial b c) e

def atTick (b c : Bool) (i : Nat) :=
  let s := badge b c
  if i%40=6 then swap false s else if i%40=16 then swap true s else s

variable (b c : Bool)

theorem updated (i : Nat) :
    act i (atTick b c i)=atTick b c (i+1) := by
  have g : ∀x y : Bool,∀j : Fin 40,act j.val (atTick x y j.val)=atTick x y (j.val+1) := by decide
  have a := g b c ⟨i%40,by omega⟩
  unfold act atTick at *
  simpa only [show i%40%40=i%40 by omega,show (i%40+1)%40=(i+1)%40 by omega] using a

theorem history (j : Nat) :
    (initial b c).history program 0 (j+1)=datum (Carillon.pair (atTick b c (j+1))) := by
  induction j with
  | zero => cases b <;> cases c <;> rfl
  | succ j ih =>
    rw [Register.history,ih,Nat.zero_add,program,Carillon.translated,updated]

theorem cyclic : Cyclic program 0 cycle := by
  refine ⟨by decide,fun i _ => ?_⟩
  have a : act (i+cycle)=act i := by
    funext r
    rw [act,act,show (i+cycle)%40=i%40 by unfold cycle;omega]
  rw [program,program,a]

theorem here (e : Row) (j : Nat) :
    Station (run (start b c e) (period*(j+1))) program (j+1)
      (datum (Carillon.pair (atTick b c (j+1)))) := by
  have q := (install.station program (initial b c) e).each (j+1)
  rw [history,Nat.zero_add] at q
  exact q

theorem restored (e : Row) (j : Nat) (l : 0<j) :
    run (start b c e) (pace*j) 1=c := by
  have t := (Register.cells (here b c e (cycle*j-1)).2).2.1
  rw [Nat.sub_add_cancel (show 1≤cycle*j by unfold cycle;omega),←Nat.mul_assoc,atTick,
    show (cycle*j)%40=0 by unfold cycle;omega] at t
  rw [pace,t]
  cases b <;> cases c <;> rfl

end Rule30.Copper.Chord
