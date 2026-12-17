import Rule30.TrackKilnCross

/-!
The two visible bits are the high positions of a sixth-generation
X slot at the end of the source tape, padded by zeros if that slot
is absent. The other six bits of that slot are not certified here.
-/
namespace Rule30.TrackKiln.Unit.Pair
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Plan Planes
set_option Elab.async false
set_option maxHeartbeats 2000000

def elapsed6 (w : Word) := elapsed4 w+20*(produced w).length
def earlier (w : Word) (i : Nat) := ((selected w).take (i/4)).flatMap expansion
def offset (w : Word) (i : Nat) := 8*((earlier w i).length/2)+8
def atEnd (w : Word) (i : Nat) :=
  (((after program w (elapsed6 w)).tape ++ blank).drop (offset w i)).take 2

theorem sixth (w : Word) (l : w.length%4=1) :
    (after program w (elapsed6 w)).tape=Weave.input (Track.thin (produced w)) := by
  have p : phase w=false := by
    unfold phase
    apply decide_eq_false
    rw [Track.thin_length]
    omega
  have g := fourth w (by omega)
  rw [after,p] at g
  rw [elapsed6,after,Code.plus,g]
  exact congrArg CTS.Config.tape (sourceRead program (produced w))

private theorem halves (u v : Word) (l : u.length%2=0) :
    Track.thin (u++v)=Track.thin u++Track.thin v := by
  induction u using Track.thin.induct with
  | case1 => rfl
  | case2 a => simp at l
  | case3 a b u ih =>
    rw [List.length_cons,List.length_cons] at l
    rw [List.cons_append,List.cons_append,Track.thin,Track.thin,ih (by omega)]
    rfl

private theorem two (a b : Bool) :
    (((Weave.input (Track.thin (expansion a++expansion b)))++blank).drop 8).take 2=answer a b := by
  cases a <;> cases b <;> rfl

variable {w : Word} {i : Nat} {a b c d : Bool}

theorem Band.tail (h : Band w i a b c d) (last : w.length=i+7) :
    produced w=earlier w i++(expansion a++expansion b) := by
  have p := h.phase
  have s : (selected w).length=i/4+2 := by
    rw [selected,Track.thin_length,List.length_tail,Track.thin_length];omega
  have u : (selected w)[i/4]?=some a := by
    rw [position,show 4*(i/4)+2=i by omega];exact h.h0
  have v : (selected w)[i/4+1]?=some b := by
    rw [position,show 4*(i/4+1)+2=i+4 by omega];exact h.h4
  obtain ⟨lu,eu⟩ := List.getElem?_eq_some_iff.mp u
  obtain ⟨lv,ev⟩ := List.getElem?_eq_some_iff.mp v
  have r : (selected w).drop (i/4)=[a,b] := by
    rw [List.drop_eq_getElem_cons lu,List.drop_eq_getElem_cons lv,eu,ev,
      List.drop_eq_nil_of_le (by omega)]
  rw [produced,earlier]
  conv => lhs;arg 2;rw [←List.take_append_drop (i/4) (selected w),r]
  rw [List.flatMap_append,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem Band.source (h : Band w i a b c d) (last : w.length=i+7)
    (alignment : (earlier w i).length%2=0) : atEnd w i=answer a b := by
  have p := h.phase
  have e : (Weave.input (Track.thin (earlier w i))).length=8*((earlier w i).length/2) := by
    rw [Weave.length,Track.thin_length]
    omega
  rw [atEnd,sixth w (by omega),h.tail last,halves _ _ alignment,Weave.input,
    List.flatMap_append,←Weave.input,←Weave.input,List.append_assoc,offset,←e,List.drop_append]
  exact two a b

theorem Band.report (h : Band w i a b c d) (last : w.length=i+7)
    (alignment : (earlier w i).length%2=0) :
    slice (run (board w) 592) (base i+592) 2=atEnd w i := by
  rw [h.ordinary,h.source last alignment]

/-- The first generated letter controls which of two raw slots is
present next. In the shortest instance no earlier slot is needed. -/
theorem nine (p q a b c d : Bool) :
    let w := [p,q,a,false,false,false,b,c,d]
    slice (run (board w) 592) 932 2=atEnd w 2 ∧
    atEnd w 2=answer a b ∧
    ∀f g,slice (run (intervene (run (board w) 77) 2 f g) 515) 932 2=
      answer (a ^^ f) (b ^^ g) := by
  let w := [p,q,a,false,false,false,b,c,d]
  have h : Band w 2 a b c d := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨h.report rfl rfl,h.source rfl rfl,h.responds⟩

end Rule30.TrackKiln.Unit.Pair
