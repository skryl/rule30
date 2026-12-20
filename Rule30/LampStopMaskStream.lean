import Rule30.LampStopMaskWindow
/-!
A single prepared input, no copy of the selected word in a second
program. The substitution display and the stationary train belong
to the same unedited run. Projection uses only the public payload
and input length. In particular it receives no mask or polarity.
-/
namespace Rule30.LampStop.Mask
open Packet TritLatch DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Shuttle.Switch (Live)
set_option Elab.async false
set_option maxHeartbeats 2800000

def startAt (P : Word) (i : Nat) := 432*P.length+1296*i
def remaining (l : Nat) := 6*l+4
def record (x : Row) (P : Word) (i l : Nat) : Word :=
  let y := run x (startAt P i)
  let m := remaining l
  let z := position (width P (i+l)) P.length (6*i)
  single y m ++ match P with
    | [] => []
    | v::u => lead y m v ++ beacon x z 0 u
def tape (x : Row) (P : Word) (i : Nat) : Nat → Word
  | 0 => []
  | l+1 => record x P i (l+1) ++ tape x P (i+1) l
def display (x : Row) (P : Word) (l : Nat) : TrackSpool.Switch.Config P :=
  ⟨Weave.slot (run x (startAt P l+2) (origin 4+5)),tape x P 0 l⟩

variable {x : Row} {P w : Word} {K : Nat → Bool} {i : Nat} {a u : Commands}
  {p b positive : Bool}

theorem enter (h : Live x (stateBit false) (Sail.idle P.length++(a++u)))
    (d : a.length=6*i) (q : trit.execute (stateBit false) a=stateBit p) :
    Live (run x (startAt P i)) (stateBit p) u := by
  have r := h.skip
  rw [Sail.wait] at r
  have e := r.skip
  rw [←run_add,Sail.idle,List.length_replicate,d,q,
    show 216*(2*P.length)+216*(6*i)=startAt P i by unfold startAt;omega] at e
  exact e

theorem leadAt (h : Live x (stateBit p) (block (K 0) b++(program (tail K) w++finish positive)))
    (v : Bool) :
    let m := remaining (w.length+1)
    run x 137 (origin m-55)=b ∧
    lead x m v=(if b then Weave.letter v else []) ∧
    single x m=(if b then [] else Weave.letter false) := by
  rw [block,List.cons_append,judge] at h
  split at h <;> (
    simp only [List.cons_append,List.nil_append] at h
    have q := observe h v
    simp only [List.length_cons,List.length_append,length,endSize] at q
    have e : 6*w.length+4+1+1+1+1+2=remaining (w.length+1) := by unfold remaining;omega
    rw [e] at q
    exact q)

theorem read (h : Live x (stateBit false)
    (Sail.idle P.length++(a++(program K (b::w)++finish positive))))
    (d : a.length=6*i) (q : trit.execute (stateBit false) a=stateBit p) :
    record x P i (w.length+1)=Weave.input (Track.emit P b) := by
  rw [program,List.append_assoc] at h
  have s := enter h d q
  have e : 2*P.length+(a++(block (K 0) b++(program (tail K) w++finish positive))).length=
      width P (i+(w.length+1)) := by
    simp only [List.length_append,length,d,size,endSize,width];omega
  rw [block,List.cons_append] at h e
  have r := repeatMarks P.length h P.tail (k:=0) (by rw [List.length_tail];omega)
  rw [e,d] at r
  cases P with
  | nil =>
    have u := (leadAt s false).2.2
    simp only [record,u]
    cases b <;> rfl
  | cons v u =>
    obtain ⟨_,l,t⟩ := leadAt s v
    rw [List.tail_cons] at r
    simp only [record,l,t,r]
    cases b <;> rfl

theorem stream (h : Live x (stateBit false)
    (Sail.idle P.length++(a++(program K w++finish positive))))
    (d : a.length=6*i) (q : trit.execute (stateBit false) a=stateBit p) :
    tape x P i w.length=Weave.input (w.flatMap (Track.emit P)) := by
  induction w generalizing K a p i with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,tape,read h d q]
    rw [program,List.append_assoc,←List.append_assoc a] at h
    have g := ih h (i:=i+1) (by rw [List.length_append,size,d];omega)
      (p:=next p (K 0) b) (by rw [Machine.execute_append,q,blockActs])
    simp only [g,List.flatMap_cons,Weave.input,List.flatMap_append]

theorem phase (P w : Word) (K : Nat → Bool) (positive : Bool) :
    run ((code P K positive).row w) (startAt P w.length+2) (origin 4+5)=false := by
  have q := (beginAt P w K positive).skip.reg
  rw [endSize,length,acts,←run_add,
    show 432*P.length+216*(6*w.length)=startAt P w.length by unfold startAt;omega] at q
  have h := q.after (m:=12) 2 (by decide) 3 (by decide)
  rw [←run_add,show origin 4+↑(2:Nat)+↑(3:Nat)=origin 4+5 by omega] at h
  rw [←h]
  cases scan K false w <;> decide +kernel

theorem first (P w : Word) (K : Nat → Bool) (positive : Bool) :
    display ((code P K positive).row w) P w.length=Plate.substitution P w := by
  rw [display,phase,
    stream (a:=[]) (p:=false) (loaded P w K positive) (i:=0) rfl rfl]
  rfl

theorem result (P w : Word) (K : Nat → Bool) (positive : Bool) :
    let x := (code P K positive).row w
    display x P w.length=Plate.substitution P w ∧
    (∀ t,pulse.fires (run x t) ↔ date P w.length≤t ∧
      (t-date P w.length)%17=0 ∧ (if positive then ¬clear K w else clear K w)) ∧
    (pulse.eventually x ↔ if positive then ¬clear K w else clear K w) :=
  ⟨first _ _ _ _,train _ _ _ _,detects _ _ _ _⟩

end Rule30.LampStop.Mask
