import Rule30.QueueDialDepthSource

/-! One width-dependent date strictly inside the actual generated write. The source trajectory never enters this expression. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Depth
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096

open ForwardLoom.Bobbin (X Y source)
open ForwardLoom.Bobbin.Fifo (letters children)
open ForwardLoom.Bobbin.Fifo.Depth (tree)
open Copper.Loom (joined)
open Seal (Layout)
open Flare.Mill.Socket (deadline)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "loadXY" => ForwardLoom.Bobbin.Fifo.load
set_option maxHeartbeats 500000


def pace (u : Word) := Seal.period bob (loadXY u)
def beat (u : Word) := 2^(2*count u-3)
def cycles (u : Word) := pace u*beat u
def delay (u : Word) := 143*cycles u
def timeAt (u : Word) (k : Nat) := pace u*Binary.elapsed bob (loadXY u) k

theorem bounds (k : Nat) (w : Word) :
    2*2^(k+w.length)≤age k w ∧ age k w≤5*2^(k+w.length) := by
  obtain ⟨l,h⟩ := Binary.bounds w
  rw [Nat.pow_succ] at h
  have p := Nat.two_pow_pos w.length
  rw [age,Nat.pow_add,Nat.mul_left_comm 2 (2^k),Nat.mul_left_comm 5 (2^k)]
  exact ⟨Nat.mul_le_mul_left _ (by omega),Nat.mul_le_mul_left _ (by omega)⟩

theorem periodPositive (u : Word) : 0<pace u := Nat.two_pow_pos _

theorem interval (v : Word) :
    let u := false::true::v
    Binary.elapsed bob (loadXY u) (opening u)<143*beat u ∧
    143*beat u+10<Binary.elapsed bob (loadXY u) (opening u+1) := by
  intro u
  have a : steps (loadXY u) (opening u)=true::rest v := before _
  have b : steps (loadXY u) (opening u+1)=rest v++X := following _
  have g : 3≤count u := by unfold u;rw [span,List.length_cons,List.length_cons];omega
  have e : 2*count u=2*count u-3+3 := by omega
  have e' : 2*count u+5=2*count u-3+8 := by omega
  have i := (bounds (opening u) (true::rest v)).2
  have j := (bounds (opening u+1) (rest v++X)).1
  have z : opening u+(true::rest v).length=2*count u := (widths _).1
  have y : opening u+1+(rest v++X).length=2*count u+5 := (widths _).2
  rw [z,e,Nat.pow_add,←beat,show 2^3=8 by decide] at i
  rw [y,e',Nat.pow_add,←beat,show 2^8=256 by decide] at j
  have s : age 0 (loadXY u)≤5*beat u := by
    refine Nat.le_trans (bounds _ _).2 (Nat.mul_le_mul_left _ ?_)
    rw [Nat.zero_add,←count]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have q : 0<beat u := Nat.two_pow_pos _
  change age (opening u) (steps (loadXY u) (opening u))-age 0 (loadXY u)<_ ∧
    _<age (opening u+1) (steps (loadXY u) (opening u+1))-age 0 (loadXY u)
  rw [a,b]
  omega

theorem window (v : Word) :
    let u := false::true::v
    timeAt u (opening u)<delay u ∧ delay u+10<timeAt u (opening u+1) := by
  intro u
  obtain ⟨h,g⟩ := interval v
  have e := Nat.mul_lt_mul_of_pos_left h (periodPositive u)
  have z := Nat.mul_lt_mul_of_pos_left g (periodPositive u)
  have p := periodPositive u
  change pace u*_ < pace u*(143*beat u) at e
  change pace u*(143*beat u+10)<pace u*_ at z
  rw [Nat.mul_left_comm _ 143] at e
  rw [Nat.mul_add,Nat.mul_left_comm _ 143] at z
  exact ⟨e,by unfold delay cycles timeAt;unfold u at *;omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Depth
