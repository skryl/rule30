import Rule30.QueueDialSealBoard

/-! The activation mask and a literal tape execute on the same Rule 30 orbit. Any live command has its unique physical wait and parse. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Seal
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096

open Flare (inspect interior)
namespace Layout
variable (q : Layout)

def runner : Clock where
  x := q.board
  d := q.origin
  P := period q.p q.w
  E := age 0 q.w
  H := q.stable
  B j := (q.origin-inspect 9 (2^(order q.p q.w+j))).toNat
  L j := by
    have := interior 9 (2^(order q.p q.w+j))
    have := q.ordered
    rw [period,←Nat.pow_add,show q.origin-↑(q.origin-inspect 9 (2^(order q.p q.w+j))).toNat=
        inspect 9 (2^(order q.p q.w+j)) by omega]
    exact q.west.changed _

theorem loaded : Binary.Loaded q.runner q.p := by
  unfold Binary.Loaded Binary.table
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i h g
  rw [List.getElem_ofFn]
  change q.board (q.origin+↑i)=_
  rw [q.literal _ (by omega),rail,show (q.origin+↑i-q.origin).toNat=i by omega,
    List.getElem?_append_left g,List.getElem?_eq_getElem g]
  rfl

def tape (x : Row) :=
  List.ofFn fun i : Fin q.w.length => x (q.origin+↑(raw q.p).length+↑i.val)

theorem input : q.tape q.board=q.w := by
  unfold tape
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i h g
  rw [List.getElem_ofFn,q.literal _ (by omega),rail,
    show (q.origin+↑(raw q.p).length+↑i-q.origin).toNat=(raw q.p).length+i by omega,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem g]
  rfl

theorem calibration : q.runner.E=age 0 (q.tape q.board) := by rw [input];rfl

def visit (k : Nat) := period q.p q.w*elapsed q.p q.w k

theorem active (k : Nat) : q.runner.row (elapsed q.p q.w k)=frame q.board (q.visit k) := rfl

theorem parseAt (k : Nat) (l : live q.p q.w k) :
    let s := Flare.Focus.Path.state q.p q.w k
    Binary.State q.runner s (elapsed q.p q.w k) ∧
    (∀j v,parse q.runner (raw q.p).length (frame q.board (q.visit k)) j v=true ↔ k=j ∧ v=s.tape) := by
  obtain ⟨a,e,h⟩ := Binary.reaches (c:=q.runner) rfl l
  exact ⟨⟨k,a,e,h⟩,Binary.parsed _ e h⟩

theorem advance (k : Nat) (l : live q.p q.w (k+1)) :
    let s := Flare.Focus.Path.state q.p q.w k
    ∃ t,0<t ∧ (∀v,Move q.runner (shape q.p) (frame q.board (q.visit k)) v ↔ v=t) ∧
      q.visit k+period q.p q.w*t=q.visit (k+1) ∧
      Binary.State q.runner (CTS.next s) (elapsed q.p q.w (k+1)) := by
  obtain ⟨_,_,t,h,z,d,a⟩ := Binary.move q.loaded rfl l
  rw [d] at a
  refine ⟨t,h,z,?_,a⟩
  rw [visit,visit,←Nat.mul_add,d]

theorem rising (k i : Nat) (l : live q.p q.w k) (v : i<k) : q.visit i<q.visit k :=
  Nat.mul_lt_mul_of_pos_left (Binary.earlier q.loaded rfl l v) (Nat.two_pow_pos _)

end Layout

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Seal
