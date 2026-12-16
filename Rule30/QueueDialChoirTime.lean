import Rule30.QueueDialChoirRun

/-! All matching launches and their common carrier crossing precede completion of the append. All genuine empty tapes precede the first stationary report. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 65000

open Flare.Mill (slide slideRun)


variable (u : Pairs)

theorem factor :
    delay u=unit u*(2*Binary.body (template u.length)+5) := by
  rw [delay,cycles,epoch,age,unit,pace,Weft.index,Nat.mul_assoc (143*period u),
    Nat.mul_assoc 143]

theorem width : (template u.length).length=Lace.Mark.width u.length := by
  have e : Lace.Mark.rest.length=22 := rfl
  rw [template,List.length_cons,List.length_append,List.length_replicate,List.length_append,
    List.length_replicate,e,Lace.Mark.width];omega

theorem large : 0<pace u ∧ Weft.index u≤unit u ∧ unit u*Weft.size u≤delay u ∧ 143*unit u≤delay u := by
  have a : 0<period u := Nat.two_pow_pos _
  have b : 0<pace u := by unfold pace;omega
  have g : Weft.index u<2^Weft.index u := Nat.lt_two_pow_self
  have z : 2^Weft.index u≤unit u := Nat.le_mul_of_pos_left _ b
  have r := (Binary.bounds (template u.length)).1
  rw [width,←Weft.size] at r
  have t : 2^8≤Weft.size u := Nat.pow_le_pow_right (by decide) (by unfold Lace.Mark.width;omega)
  rw [show 2^8=256 by decide] at t
  rw [factor,Nat.mul_comm 143]
  exact ⟨b,by omega,Nat.mul_le_mul_left _ (by omega),Nat.mul_le_mul_left _ (by omega)⟩

theorem room (h : sameBits u=true) (t : Nat) :
    delay u+t+1000*unit u≤visit u t (Weft.rank u) := by
  obtain ⟨v,a,b⟩ := Lace.Mark.writing u
  change Weft.tape u (Weft.index u)=sameBits u::v at a
  change Weft.tape u (Weft.rank u)=_ at b
  rw [h] at a
  rw [if_pos h] at b
  rw [fixed u h] at a
  have e := width u
  rw [a,List.length_cons] at e
  have r : 2^8≤2^v.length := Nat.pow_le_pow_right (by decide) (by unfold Lace.Mark.width at e;omega)
  rw [show 2^8=256 by decide] at r
  rw [visit,b,factor,a,age,Weft.rank,Nat.pow_succ,←Nat.mul_assoc (pace u),←Nat.mul_assoc (pace u),
    ←unit,Nat.mul_assoc (unit u),Nat.add_comm _ t,Nat.add_assoc,Nat.mul_comm 1000,←Nat.mul_add]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rw [Binary.body,Binary.appended,show Binary.body [false]=1 from rfl,Bool.toNat_true];omega

theorem terminal (h : sameBits u=true) (t : Nat) (l : t<143) :
    let s := Lace.Mark.endAt u.length
    live bob (Lace.Mark.input u) s ∧ Weft.tape u s=[] ∧ visit u t s<due u := by
  intro s
  have a := (Lace.Mark.agrees u).mp h
  have b : Weft.tape u s=[] := (Lace.Mark.exactEnd u _).mpr ⟨a,Nat.le_refl _⟩
  refine ⟨Lace.Mark.through u s (fun _ => Nat.le_refl _),b,?_⟩
  have g : s=Weft.index u+Lace.Mark.width u.length+5 := by
    unfold s Weft.index Lace.Mark.endAt Lace.Mark.index Lace.Mark.width;omega
  have z : visit u t s=t+unit u*Weft.size u*160 := by
    rw [visit,b,age,g,show Binary.body []=0 from rfl,Nat.pow_add _ _ 5,Nat.pow_add,
      show 2^5=32 by decide,show 2*0+5=5 by decide,Nat.mul_assoc _ 32 5]
    unfold unit Weft.size
    rw [Nat.mul_assoc (pace u),Nat.mul_assoc (pace u)]
  have y := (large u).2.2.1
  unfold due opening Lead.due station Lead.station delay at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
