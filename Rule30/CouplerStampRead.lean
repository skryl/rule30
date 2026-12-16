import Rule30.CouplerStampSend

/-! On every actual strobe the easternmost high reaches a
new stationary column. From that high, the column has a
finite word that identifies this input among all such columns. -/
namespace Rule30.Coupler.Stamp
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit east
open Queue (launch)
open Queue.Fast (Clock)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Current (yard setup encode clock epoch boot offset)
open QueueVeto.FuseLine (path front ribbon)
open Queue.Flare (center phase same)
open Queue.Flare.Mill (slide slideRun)
open Center.Reverse (word short)
open Ruler (frame)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false
open Queue.Fast (raw)
open Queue.Flare.Focus (rawOrigin power room orderOf)
open Chorus (east led)
open Seal (leader tail label code tip record)
open Track.Shape (payload_length)
open Current (stamp span hops Hear spanEq slope carried stopped enough date Range place openPin)
open Surge (rank scale)

variable (P u : Word) (n j : Nat)

def strobe := (clock (label P u)).P*n

theorem read (l : ↑j≤east (label P u)) :
    record P u (strobe P u n) j=serial (label P u) j := by
  let Q := label P u
  let b := offset Q u+↑(strobe P u n)
  have h : run ((code P).row u) (strobe P u n)=
      slide ((clock Q).row (epoch u+n)) (-b) := by
    rw [Seal.installed]
    funext i
    rw [slide,←place]
    unfold b strobe Q
    congr 1
    omega
  rw [Seal.record,run_add,h,slideRun,slide,Seal.tip,
    show east (label P u)+offset (label P u) u+↑(strobe P u n)+ -b=east Q by
       unfold b Q;omega]
  apply light_cone
  intro i e _
  exact (clock Q).fixed _ i (by change 0≤i;unfold Q at e;omega)

def Signature (x : Row) (s : Int) (Q : Word) :=
  ∃t,Chorus.Wake x s t ∧ ∀j : Nat, ↑j≤east Q → run x (t+j) s=serial Q j

theorem names (R : Word) :
    Signature ((code P).row u) (tip P u+↑(strobe P u n)) R ↔ R=label P u := by
  have w := Seal.wake P u (strobe P u n)
  constructor
  · rintro ⟨t,h,d⟩
    rw [Chorus.unique h w] at d
    apply different
    intro i e
    exact (d i (by omega)).symm.trans (read P u n i (by omega))
  rintro rfl
  exact ⟨_,w,read P u n⟩

def wakeSite (P u : Word) (j n : Nat) := tip P u+↑(time P u j n)

theorem identity (v : Word) :
    Signature ((code P).row u) (wakeSite P u j n) (label P v) ↔ v=u := by
  rw [wakeSite,show time P u j n=strobe P u (stamp P u j n) from rfl,names]
  simp only [Seal.label,List.append_cancel_left_eq,List.cons.injEq,true_and]

theorem receives :
    Chorus.Admits ((code P).row u) (wakeSite P u j n) (station P u j n) ↔ Heard P u j n 0 := by
  have y := Seal.wake P u (time P u j n)
  rw [Heard,run,line]
  constructor
  · rintro ⟨t,h,k⟩
    rw [Chorus.unique h y,Seal.installed] at k
    exact k
  intro h
  refine ⟨_,y,?_⟩
  rw [Seal.installed]
  exact h

end Rule30.Coupler.Stamp
