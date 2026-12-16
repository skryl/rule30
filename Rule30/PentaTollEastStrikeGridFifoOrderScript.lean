import Rule30.PentaTollEastStrikeGridFifoOrderTarget

/-! A finite transducer expands the original suffix a bounded number
of times. The first high, its first appendant and all descendants of
that appendant are optional. Only the packet knows whether they exist.
All initial western cells are identical for the two first bits. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 690

def fixed (m : Mode) (w : Word) : Script := w.map fun b => ⟨.literal b,m⟩
def gated (w : Word) : Script := w.map fun b => ⟨.optional b,.hold⟩
def erase : Script := [⟨.quiet,.clear⟩]

def frontPass (b : Bool) (v : Word) : Script :=
  [⟨.literal b,.save⟩] ++ fixed .hold v ++ gated U ++ fixed .hold (out true v)
def middlePass (a : Bool) : Script := gated (out a U) ++ if a then erase else []
def lastPass (a c : Bool) (g : Word) : Script :=
  if c then fixed .hold g ++ gated (out true (out a U)) ++ fixed .hold (out true g) ++ erase
  else fixed .save g

def compile : Word → Script
  | [] => []
  | b::v =>
    let a := turn true v
    let f := out true v
    let c := turn a f
    let g := out a f
    frontPass b v ++ middlePass a ++ lastPass a c g

theorem flags (u v : Script) (q : Bool) : finishFlag q (u++v)=finishFlag (finishFlag q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,finishFlag,finishFlag,ih]

theorem output (u v : Script) (q : Bool) :
    symbols q (u++v)=symbols q u++symbols (finishFlag q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih =>
    rw [List.cons_append,symbols,symbols,finishFlag,ih]
    cases b.face.valid q <;> rfl

theorem keep (v : Word) (q : Bool) :
    symbols q (fixed .hold v)=v ∧ finishFlag q (fixed .hold v)=q := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons b v ih =>
    change b::symbols q (fixed .hold v)=b::v ∧ finishFlag q (fixed .hold v)=q
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem select (v : Word) (q : Bool) :
    symbols q (gated v)=(if q then v else []) ∧ finishFlag q (gated v)=q := by
  cases q <;> induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons b v ih =>
    simp only [gated,List.map_cons,symbols,finishFlag,Op.put,Face.valid,Face.value,update,
      Bool.false_and,Bool.true_and,Bool.false_eq_true,if_true,if_false] at *
    exact ⟨by rw [ih.1],ih.2⟩

theorem accumulate (v : Word) (q : Bool) :
    symbols q (fixed .save v)=v ∧ finishFlag q (fixed .save v)=(q || v.any id) := by
  induction v generalizing q with
  | nil => exact ⟨rfl,by simp [fixed,finishFlag]⟩
  | cons b v ih =>
    change b::symbols (q || b) (fixed .save v)=b::v ∧
      finishFlag (q || b) (fixed .save v)=(q || (b::v).any id)
    rw [(ih _).1,(ih _).2,List.any_cons,Bool.or_assoc]
    exact ⟨rfl,rfl⟩

theorem input (v : Word) (b : Bool) :
    symbols false (frontPass b v)=(b::v)++firstBits (b::v) ∧
      finishFlag false (frontPass b v)=b := by
  have e : finishFlag false [⟨.literal b,.save⟩]=b := by cases b <;> rfl
  simp only [frontPass,output,flags,e,(keep _ _).1,(keep _ _).2,(select _ _).1,(select _ _).2,
    List.append_assoc]
  cases b <;> exact ⟨rfl,trivial⟩

theorem middle (a b : Bool) :
    symbols b (middlePass a)=(if b then out a U else []) ∧
      finishFlag b (middlePass a)=(b && !a) := by
  cases b <;> cases a <;> exact ⟨rfl,rfl⟩

theorem tailOutput (a c : Bool) (g : Word) (b : Bool) :
    let u := if b then out a U else []
    symbols (b && !a) (lastPass a c g)=g++(if c then out c (u++g) else []) ∧
      finishFlag (b && !a) (lastPass a c g)=(!c && (u++g).any id) := by
  have t : turn true (if b then out a U else [])=true := by cases b <;> cases a <;> rfl
  cases c
  · simp only [lastPass,Bool.false_eq_true,if_false,List.append_nil,(accumulate _ _).1,
      (accumulate _ _).2,List.any_append,Bool.not_false,Bool.true_and]
    cases b <;> cases a <;> exact ⟨trivial,rfl⟩
  simp only [lastPass,if_true,output,flags,(keep _ _).1,(keep _ _).2,
    (select _ _).1,(select _ _).2,outAppend,t,List.append_assoc]
  cases b <;> cases a <;> simp [erase,symbols,finishFlag,Face.valid,Op.put,update] <;> rfl

theorem compiled (w : Word) : symbols false (compile w)=transcript w ∧
    finishFlag false (compile w)=verdict w := by
  cases w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b v =>
    let a := turn true v
    let f := out true v
    let c := turn a f
    let g := out a f
    have e : compile (b::v)=frontPass b v ++ middlePass a ++ lastPass a c g := rfl
    rw [e,output,output,flags,flags,flags,(input v b).1,(input v b).2,
      (middle a b).1,(middle a b).2,(tailOutput a c g b).1,(tailOutput a c g b).2,
      transcript,lastBits,residual,verdict,optional,common]
    simp only [List.append_assoc]
    exact ⟨rfl,rfl⟩

theorem commonPrefix (b : Bool) (v : Word) :
    compile (b::v)=⟨.literal b,.save⟩::(compile (false::v)).tail := by
  simp [compile,frontPass]

theorem liveStart (w : Word) :
    (compile w).head?.map Op.face=w.head?.map Face.literal := by
  cases w with
  | nil => rfl
  | cons b v => rw [commonPrefix];rfl

theorem share (v : Word) : plan (compile (false::v))=plan (compile (true::v)) := by
  rw [commonPrefix false v,commonPrefix true v]
  funext i
  cases i <;> rfl

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
