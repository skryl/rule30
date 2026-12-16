import Rule30.QueueVetoXnorCompare

/-! A diagnostic edit of exactly site 278 in the measured row.
The ordinary installations in XnorAlarm never perform the edit. -/
namespace Rule30.QueueVeto.Xnor
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open TrackChime
open TrackChime.Vane (P length)
open Weave (Machine)
set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Ready)
open Fir (view)
open Packet (Has)
open Beacon.Long (test)

def edit (x : Row) : Row := fun j => if j=278 then !(x j) else x j

variable {x : Row} {a b v : Bool} {t i : Nat}

def Returned (x : Row) (v : Bool) :=
  Ready (run x 830) (Vane.chamber Vane.control) (Octet.branch v)

theorem veto (g : Vane.Armed x) (f : Flight x a b) :
    Returned (edit (run x 13732)) (decide (a≠b)) := by
  let p := view (edit (run x 13732)) 276
  have y : Routing.Op.LeftEq p (Octet.target (Vane.chamber Vane.control)) := by
    intro i h
    unfold p
    rw [view,edit,if_neg (by omega)]
    exact Octet.arrival (loaded g) i h
  have z := arrival (loaded g) f
  have h : Has p 0 2 2 := by
    intro k l
    unfold p
    rw [view,edit,if_neg (by omega)]
    have eq : ∀ u v : Bool,∀ j : Fin 2,(2:Nat).testBit j.val=(answer u v).testBit j.val :=
      by decide
    rw [eq a b ⟨k,l⟩]
    exact z k (by omega)
  have r : Octet.read p=decide (a≠b) := by
    obtain ⟨r,s,t⟩ := bits (loaded g) f
    change Eye.logic (!(run x 13732 278)) (run x 13732 279) (run x 13732 280)=_
    rw [r,s,t]
    cases a <;> cases b <;> decide
  have c := Octet.contact y h
  rw [r] at c
  unfold p at c
  have w (u : Row) : view (view u 276) (-276)=u := by
    funext j;rw [view,view,←Int.add_assoc,show (276:Int)+(-276)=0 by decide,Int.zero_add]
  rw [Fir.view_run,w] at c
  exact c

def Latched (x : Row) (i : Nat) (v : Bool) :=
  Ready x (Vane.setup Vane.control) (Octet.encode 2 (Vane.phase i) (Vane.remembered v))

theorem retained (r : Returned x v) : Latched (run x 1034844) 1 v := by
  have g := Bridge.update Vane.table (y:=Sequence.lay Octet.pad Vane.control) r
  have z := Sequence.send (cs:=Octet.pad) (y:=Vane.control) g
  rw [←run_add,←run_add,Octet.cost] at z
  have h : Sequence.eval Octet.pad (Vane.table (Octet.branch v))=
      Octet.encode 2 (Vane.phase 1) (Vane.remembered v) := by cases v <;> decide +kernel
  rw [h] at z
  exact ⟨z.base.trans Vane.released,z.word⟩

theorem returns (g : Latched x i v) : Latched (run x 1048576) (i+1) v := by
  have z := Vane.step g
  have h : ∀d b q,Vane.next d (Vane.remembered q) b=Vane.remembered q := by decide +kernel
  rw [h,←Vane.flip] at z
  exact ⟨z.base.trans Vane.released,z.word⟩

theorem loop (r : Returned x v) (n : Nat) :
    Latched (run x (1034844+1048576*n)) (n+1) v := by
  induction n with
  | zero => exact retained r
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,run_add x _ 1048576]
    exact returns ih

end Rule30.QueueVeto.Xnor
