import Rule30.CopperCodaRotor
import Rule30.QueueDialSealClock

/-! A stationary wheel supports the full moving binary Queue on the same row. The adjacent right-hand field starts with the literal program and tape. -/
namespace Rule30.Copper.Coda
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)


set_option Elab.async false
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock raw shape)
open Flare.Focus.Path (state live)
open Binary (age parse Move elapsed)
open Dial.Seal (width radius order)

def rail (p : CTS.Program) (w : Word) : Row := fun i =>
  ((raw p++w)[(i-3).toNat]?).getD false

structure Layout where
  p : CTS.Program
  w : Word
  row : Row
  delay : Nat
  block : Nat
  tail : ∀i≥(3:Int),row i=rail p w i
  rotation : Drift row delay block

namespace Layout
variable (q : Layout)

def limit := (3:Int)+↑(width q.p q.w)

theorem blank (i : Int) (u : q.limit≤i) : q.row i=false := by
  unfold limit Dial.Seal.width at u
  rw [q.tail _ (by omega),rail,List.getElem?_eq_none (by rw [List.length_append];omega)]
  rfl

def pace := 2^order q.p q.w

theorem stable : Same q.row q.pace 3 := by
  intro i u
  have e := RayPeriod.blank q.blank (radius q.p q.w) ((radius q.p q.w).log2+1)
    Nat.lt_log2_self 0 i (by unfold limit radius;omega)
  rw [Nat.zero_add,Ruler.origin] at e
  exact e

def clock : Clock where
  x := q.row
  d := 3
  P := q.pace
  E := age 0 q.w
  H := q.stable
  B j := find q.row 3 q.delay q.block (order q.p q.w+j)
  L j := by
    have t := q.stable.mul (2^j)
    rw [Nat.mul_comm,pace,←Nat.pow_add] at t
    rw [pace,←Nat.pow_add]
    exact q.rotation.bound _ t

theorem loaded : Binary.Loaded q.clock q.p := by
  unfold Binary.Loaded Binary.table
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i h g
  rw [List.getElem_ofFn]
  change q.row (3+↑i)=_
  rw [q.tail _ (by omega),rail,show ((3:Int)+↑i-3).toNat=i by omega,
    List.getElem?_append_left g,List.getElem?_eq_getElem g]
  rfl

def tape (x : Row) :=
  List.ofFn fun i : Fin q.w.length => x (3+↑(raw q.p).length+↑i.val)

theorem input : q.tape q.row=q.w := by
  unfold tape
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i h g
  rw [List.getElem_ofFn,q.tail _ (by omega),rail,
    show ((3:Int)+↑(raw q.p).length+↑i-3).toNat=(raw q.p).length+i by omega,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem g]
  rfl

def visit (k : Nat) := q.pace*elapsed q.p q.w k

theorem atRank (k : Nat) (l : live q.p q.w k) :
    let s := state q.p q.w k
    Binary.State q.clock s (elapsed q.p q.w k) ∧
    (∀j v,parse q.clock (raw q.p).length (frame q.row (q.visit k)) j v=true ↔
      k=j ∧ v=s.tape) := by
  obtain ⟨a,e,h⟩ := Binary.reaches (c:=q.clock) rfl l
  exact ⟨⟨k,a,e,h⟩,Binary.parsed _ e h⟩

theorem next (k : Nat) (l : live q.p q.w (k+1)) :
    let s := state q.p q.w k
    ∃ t,0<t ∧ (∀v,Move q.clock (shape q.p) (frame q.row (q.visit k)) v ↔ v=t) ∧
      q.visit k+q.pace*t=q.visit (k+1) ∧
      Binary.State q.clock (CTS.next s) (elapsed q.p q.w (k+1)) := by
  obtain ⟨_,_,t,h,z,d,a⟩ := Binary.move q.loaded rfl l
  rw [d] at a
  refine ⟨t,h,z,?_,a⟩
  rw [visit,visit,←Nat.mul_add,d]

theorem rising (k i : Nat) (l : live q.p q.w k) (v : i<k) : q.visit i<q.visit k :=
  Nat.mul_lt_mul_of_pos_left (Binary.earlier q.loaded rfl l v) (Nat.two_pow_pos _)

end Layout

end Rule30.Copper.Coda
