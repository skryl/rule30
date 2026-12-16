import Rule30.TrackLyricLiteralSuffix

/-! An exact register invariant at every original command. In an
incomplete letter the first high may or may not have been consumed.
If it has not, the missing record could only be a rule-one record,
which has a low on the tested residue. -/
namespace Rule30.TrackLyric.Literal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Interval (state)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1000

def written (w : Word) (k : Nat) := (state w k).tape.drop (8*w.length-k)
def emit (x : Word) := Code.emit (p:=Weave.program Interval.step.compile) (Weave.slot false) x

theorem exactPrefix (w x y : Word) (h : Weave.input w=x++y) :
    written w x.length=emit x := by
  have e := congrArg List.length h
  rw [Weave.length,List.length_append] at e
  have p := Code.passBy (p:=Weave.program Interval.step.compile) (Weave.slot false) x y
  change (iterateSource CTS.next
    (⟨Weave.slot false,Weave.input w⟩ : CTS.Config (Weave.program Interval.step.compile))
    x.length).tape.drop (8*w.length-x.length)=_
  rw [h,p,show 8*w.length-x.length=y.length by omega]
  exact List.drop_left

theorem partialRecord (b : Bool) (n : Nat) (l : 0<n) (h : n≤8) :
    emit ((Weave.letter b).take n)=Weave.middle (Interval.step.compile.write false b) ∨
      b=true ∧ emit ((Weave.letter b).take n)=[] := by
  have v : ∀j : Fin 8,∀a : Bool,
      emit ((Weave.letter a).take (j.val+1))=Weave.middle (Interval.step.compile.write false a) ∨
      a=true ∧ emit ((Weave.letter a).take (j.val+1))=[] := by decide +kernel
  simpa only [show n-1+1=n by omega] using v ⟨n-1,by omega⟩ b

theorem midway (u v : Word) (b : Bool) (n : Nat) (l : 0<n) (h : n≤8) :
    written (u++b::v) (8*u.length+n)=records (u++[b]) ∨
      b=true ∧ written (u++b::v) (8*u.length+n)=records u := by
  let z := Weave.letter b
  have j : z.length=8 := by cases b <;> rfl
  have p := exactPrefix (u++b::v) (Weave.input u++z.take n) (z.drop n++Weave.input v) (by
    rw [List.append_assoc,←List.append_assoc (z.take n),List.take_append_drop]
    unfold Weave.input
    rw [List.flatMap_append,List.flatMap_cons])
  rw [List.length_append,Weave.length,List.length_take,j,Nat.min_eq_left h,
    emit,Eight.emit.append,Weave.length,Weave.fixed,Weave.written] at p
  have w : records (u++[b])=records u++Weave.middle (Interval.step.compile.write false b) := by
    unfold records Weave.middle
    rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_append]
  change written _ _=records u++emit (z.take n) at p
  rw [p,w]
  rcases partialRecord b n l h with a|⟨a,d⟩
  · exact .inl (congrArg _ a)
  exact .inr ⟨a,by rw [show emit (z.take n)=[] from d,List.append_nil]⟩

theorem beforeNext (u v : Word) (b : Bool) (n : Nat) (l : 0<n) (h : n≤8) :
    Masked.flag mask (Weave.input (u++b::v)) (8*u.length+n)=true ↔ event (u++[b]) := by
  rw [←collected (u++[b]) v,List.append_assoc,List.singleton_append,
    Masked.fires,Masked.fires,List.length_append,List.length_singleton]
  apply exists_congr
  intro i
  unfold mask
  simp only [decide_eq_true_eq]
  constructor <;> rintro ⟨x,z,e⟩ <;> exact ⟨by omega,z,e⟩

theorem skipTrue (u : Word) : event (u++[true]) ↔ event u := by
  simp only [event,List.count_pos_iff,List.mem_iff_getElem?,Interval.selected,
    pick_at_of_pos (by decide : 0<4)]
  apply exists_congr
  intro i
  by_cases d : 4*i+2<u.length
  · rw [List.getElem?_append_left d]
  rw [List.getElem?_eq_none (Nat.le_of_not_lt d),List.getElem?_append_right (Nat.le_of_not_lt d)]
  cases 4*i+2-u.length <;> simp

theorem every (w : Word) (k : Nat) (l : k≤8*w.length) :
    Masked.flag mask (Weave.input w) k=true ↔ marked (written w k) := by
  by_cases a : k=0
  · subst k
    have z : written w 0=[] := by
      have b := exactPrefix w [] (Weave.input w) (by simp)
      exact b
    rw [z];simp [Masked.flag,marked]
  let m := (k-1)/8
  let n := k-8*m
  have r : m<w.length := by unfold m;omega
  have g : 0<n := by unfold n m;omega
  have h : n≤8 := by unfold n m;omega
  let u := w.take m
  let b := w[m]
  let v := w.drop (m+1)
  have p : k=8*u.length+n := by
    rw [show u.length=m by unfold u;rw [List.length_take,Nat.min_eq_left (by omega)]]
    unfold n m
    omega
  have d : w=u++b::v := by
    have q := List.take_append_drop m w
    rw [List.drop_eq_getElem_cons r] at q
    exact q.symm
  rw [p,d,beforeNext u v b n g h]
  rcases midway u v b n g h with z|⟨e,z⟩
  · rw [z,←generatedTail_eq (u++[b]) [],suffix]
  rw [z,e,skipTrue,←generatedTail_eq u [],suffix]

theorem register (w east : Word) (k : Nat) (l : k<8*w.length) :
    run ((install w).row east) (524288*k) 2=false ↔ marked (written w k) := by
  rw [(original _ east l).2.2.2,←every w k (by omega)]
  simp

end Rule30.TrackLyric.Literal
