import Rule30.ForwardLoomB67ParityCopy

namespace Rule30.ForwardLoom.B67.Parity
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open Bobbin.Dispatch (parity)
set_option Elab.async false

open Quad.Glider.Courier
open Cable
open Bobbin.Dispatch (Timed setup tempo start onTime read tap writing evaluate xorWith reports splice)

def ops (w v : Word) := w.map xorWith ++ v.map copy
def board (P w v : Word) := panel P false (ops w v)

theorem size (w v : Word) : (ops w v).length=w.length+v.length := by simp [ops]

theorem unchanged_all (q : Bool) (v : Word) : result q (v.map copy)=q := by
  induction v with
  | nil => rfl
  | cons b v ih => rw [List.map_cons,result,unchanged,ih]

theorem compute (q : Bool) (w v : Word) : result q (ops w v)=(q ^^ parity w) := by
  have e (q : Bool) (us : List Op) : result q (us++v.map copy)=result q us := by
    induction us generalizing q with
    | nil => exact unchanged_all q v
    | cons a us ih => rw [List.cons_append,result,ih,result]
  rw [ops,e,evaluate]

theorem flags (P pre post v : Word) :
    Bobbin.Dispatch.read (board P (pre++post) v) ((pre++post).length+v.length)
      pre.length=parity pre := by
  rw [←size,board,ops,List.map_append,List.append_assoc]
  have a := carried P false (pre.map xorWith) (post.map xorWith ++ v.map copy)
  rw [List.length_map,evaluate,Bool.false_xor] at a
  exact a

def bit (x : Row) (n k : Nat) := run x (33*k+34) (start n+32-15*↑k)

theorem issue (P w pre : Word) (b : Bool) (post : Word) :
    bit (board P w (pre++b::post)) (w.length+(pre++b::post).length)
      (w.length+pre.length)=((!parity w) && b) := by
  let us := ops w pre
  let vs := copy b::post.map copy
  have a := (atPrefix P false us vs).ready
  have z := output b a.head a.marker
  rw [←Ruler.add,Ruler.frame] at z
  have sz := size w pre
  have d : us++vs=ops w (pre++b::post) := by simp [us,vs,ops]
  rw [d,size w (pre++b::post),show result false us=parity w from
     (compute false w pre).trans (Bool.false_xor _),
     show us.length=w.length+pre.length from sz] at z
  rw [bit,board]
  rw [show start (w.length+(pre++b::post).length)+32-15*↑(w.length+pre.length:Nat) =
    endpoint (start (w.length+(pre++b::post).length)) (w.length+pre.length)-2+
      ↑(33*(w.length+pre.length)+34:Nat) by unfold endpoint;omega]
  exact z

def printed (x : Row) (n k : Nat) : Word :=
  List.ofFn fun i : Fin k => bit x (n+k) (n+i.val)

theorem printed_at (P w v : Word) (i : Nat) (h : i<v.length) :
    bit (board P w v) (w.length+v.length) (w.length+i)=((!parity w) && v[i]) := by
  have e := issue P w (v.take i) v[i] (v.drop (i+1))
  rw [←List.drop_eq_getElem_cons h,List.take_append_drop,List.length_take, Nat.min_eq_left (by omega)] at e
  exact e

theorem printed_exact (P w v : Word) :
    printed (board P w v) w.length v.length=choose (parity w) v := by
  apply List.ext_getElem?
  intro i
  rw [printed,List.getElem?_ofFn]
  split
  · rename_i h
    rw [printed_at P w v i h]
    cases parity w <;> simp [choose,Z,h,List.getElem?_replicate,List.getElem?_eq_getElem h]
  rename_i h
  rw [List.getElem?_eq_none (by rw [choose_length];omega)]

theorem bridge {P : Word} {m j h : Nat} {w : Word} (p : Pulse P m j)
    (g : Fits m h w.length) (v : Word) :
    (machine P).state (false,gated m h j w v) (2+(h+2))=
      (false,(printed (board P w v) w.length v.length).flatMap (emit P)) := by
  rw [printed_exact,fork p g]

end Rule30.ForwardLoom.B67.Parity
