import Rule30.ForwardLoomDrumSchedule

/-!
A geometric invariant at every generated frame. The fixed-width
suffix still carries the pending tokens. Removing its contribution
from the absolute pulse position gives exactly 306 times the number
of generated blank records. During the final sweep the physical mark
instead stands at site 20 plus 306 times the remaining count.
-/
namespace Rule30.ForwardLoom.Drum.Source
open Weave (Hot Cold time width)
open Weave.Block
open Ruler (frame)
open HiddenTile

theorem train_add (u v : Tape) : train (u++v)=train u++train v := by
  induction u with
  | nil => simp [train]
  | cons c u ih => rw [List.cons_append,train,ih,train,List.append_assoc]

private theorem abs_strip {x : Row} {t : Nat} {j : Int} {l v : Nat}
    (h : Strip (frame x t) j l v) : Strip (run x t) (j+↑t) l v := by
  intro i hi
  rw [show j+↑t+↑i=j+↑i+↑t by omega]
  exact h _ hi

private theorem abs_cold {x : Row} {t p : Nat} {j : Int} {bs : List Weave.Block}
    (h : Cold (frame x t) j p bs) : Cold (run x t) (j+↑t) p bs := by
  induction bs generalizing j p with
  | nil => trivial
  | cons b bs ih =>
    rw [Cold] at h ⊢
    rw [show j+↑t-↑(Weave.span b)=j-↑(Weave.span b)+↑t by omega]
    exact ⟨abs_strip h.1,ih h.2⟩

theorem abs_hot {x : Row} {t : Nat} {j : Int} {b : Bool} {bs : List Weave.Block}
    (h : Hot (frame x t) j b bs) : Hot (run x t) (j+↑t) b bs :=
  ⟨abs_cold h.1,abs_strip h.2⟩

def line (b : Bool) (w : Tape) := code.row (tape (!b) b w)

theorem raw_front (b : Bool) (w : Tape) :
    Hot (frame (line b w) (rawTime b w.length)) (edge w.length-4968*↑w.length)
      b (main w) := by
  have z : Hot (frame (line b w) (latency b)) (edge w.length) b (neutral w.length++main w) :=
    (installed (!b) b w).launch
  have h := z.cross
  obtain ⟨a,_,c,d⟩ := neutral_eq b w.length
  rw [a,c,d,←Ruler.add,show (↑(4968*w.length):Int)=4968*↑w.length by omega] at h
  exact h

theorem generated (b : Bool) (w : Tape) :
    state (!b) b w (first w)=cfg 0 (second (!b) b w) ∧
    Hot (run (line b w) (stamp (!b) b w (first w)))
      (edge w.length-4968*↑w.length+↑(rawTime b w.length)) b (main w) := by
  rw [first_stamp]
  exact ⟨first_state _ _ _,abs_hot (raw_front b w)⟩

def position (b : Bool) (k n : Nat) : Int :=
  306*↑k+51390*↑n+1293-↑(time [erase] b)

theorem pulse (b : Bool) (u v : Tape) :
    Hot (run (line b (u++v)) (tokenTime b (u++v).length u))
      (position b (loads b u) v.length) b (train v++[erase]) := by
  let n := (u++v).length
  let j := edge n-4968*↑n
  have h : Hot (frame (line b (u++v)) (rawTime b n)) j b
      (lead ++ (train (u++v) ++ [erase])) := raw_front b (u++v)
  have z := h.cross
  obtain ⟨a,_,c,_⟩ := Drum.initial b
  rw [a,c,train_add,List.append_assoc] at z
  have y := z.cross
  obtain ⟨d,_,e,f⟩ := train_eq b u
  rw [d,e,←Ruler.add,←Ruler.add,show rawTime b n+(time lead b+time (train u) b)=
    tokenTime b n u by unfold tokenTime;omega] at y
  have g : j-↑(3885:Nat)-↑(34965*u.length)+↑(tokenTime b n u)=position b (loads b u) v.length := by
    have l := (Drum.initial b).2.2.2.2.2.2
    unfold j n edge position tokenTime rawTime loads
    rw [List.length_append];omega
  have q := abs_hot y
  rw [g] at q
  exact q

theorem progress (b : Bool) (u v : Tape) :
    let i := start (!b) b (u++v)+20*u.length
    state (!b) b (u++v) i=cfg (front (!b) b) (v.flatMap token++records (loads b u)) ∧
    Hot (run (line b (u++v)) (stamp (!b) b (u++v) i))
      (position b (loads b u) v.length) b (train v++[erase]) := by
  refine ⟨active b u v,?_⟩
  have e := prefix_stamp (!b) b u v 0
  rw [Nat.add_zero,(pass_rising b v).1,Nat.add_zero] at e
  rw [e];exact pulse b u v

theorem consume (b : Bool) (w : Tape) (k : Nat) (l : k+1≤loads b w) :
    let i := total (!b) b w+20*(k+1)
    let r := loads b w-(k+1)
    state (!b) b w i=cfg (front (!b) b) (records r) ∧
    Strip (run (line b w) (stamp (!b) b w i)) (306*↑r-43) 76 mark ∧
    (CTS.halted (state (!b) b w i) ↔ r=0) := by
  dsimp only
  rw [stopped,due_stamp]
  refine ⟨records_left b w _ l,?_,?_⟩
  · rw [show (↑(loads b w-(k+1)):Int)=↑(loads b w)-↑(k+1) by omega]
    exact (installed (!b) b w).record k
  have v : (!b)≠b := by cases b <;> decide
  rw [and_iff_right v];unfold index;omega

end Rule30.ForwardLoom.Drum.Source
