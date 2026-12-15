import Rule30.HiddenTileBufferClear

/-! A necessary and sufficient condition for a single reached
candidate bit to change the full detector result. The intervention
is separate from the ordinary run. -/
namespace Rule30.HiddenTile.Buffer
open Register (detector)

def pass : Command := ⟨false,false⟩
def gen : Command := ⟨true,false⟩

theorem sensitive (rs : List Command) (b : Bool) :
    (applyAll b rs=true ∧ ¬applyAll false rs=true) ↔
      b=true ∧ ∀ a∈rs, a=pass := by
  induction rs generalizing b with
  | nil => simp [applyAll]
  | cons a rs ih =>
    obtain ⟨v,r⟩ := a
    specialize ih b
    cases v <;> cases r <;> simp [applyAll,Command.next,pass] at *
    exact ih

theorem append (as rs : List Command) (e : Bool) :
    applyAll e (as++rs)=applyAll (applyAll e as) rs := by
  induction as generalizing e with
  | nil => rfl
  | cons a as ih => rw [List.cons_append,applyAll,applyAll,ih]

variable {x : Row} {e : Bool} {a : Command} {as rs : List Command}

theorem State.pivotal (p : State x (margin (as++a::rs).length) e (as++a::rs))
    (l : a.clear=false) (t : Nat) :
    (detector.fires (run x t) ∧ ¬detector.fires (intervention x as rs t)) ↔
      t=read (as++a::rs).length ∧ run x (tickAt as) (siteAt as rs)=true ∧ ∀ b∈rs, b=pass := by
  rw [p.correct,p.test l,append,applyAll,Command.next,l,if_neg (by decide : ¬false=true),
    p.exposed.1,←sensitive]
  constructor
  · rintro ⟨⟨h,v⟩,r⟩
    exact ⟨h,v,fun a => r ⟨h,a⟩⟩
  rintro ⟨h,v,r⟩
  exact ⟨⟨h,v⟩,fun a => r a.2⟩

theorem unchanged (n : Nat) (b : Bool) : applyAll b (List.replicate n pass)=b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,applyAll];rw [show pass.next b=b by cases b <;> rfl];exact ih

def before (i : Nat) := gen::List.replicate i pass
def after (n : Nat) := List.replicate n pass
def pairs (i n : Nat) : Digits :=
  (true,true)::List.replicate i (true,false)++(true,false)::List.replicate n (true,false)

theorem sample (i n : Nat) :
    encode add (wire (pairs i n))=before i++pass::after n := by
  rw [encoded]
  simp [pairs,before,after,List.map_replicate]
  exact ⟨rfl,rfl⟩

theorem decisive (i n : Nat) :
    let x := adder.row (wire (pairs i n))
    let s := tickAt (before i)
    let z := siteAt (before i) (after n)
    run x s z=true ∧ run x (s+48) (z-17)=true ∧
    detector.eventually x ∧ ∀ t, ¬detector.fires (intervention x (before i) (after n) t) := by
  dsimp only
  have p := initial (encode add) (wire (pairs i n))
  rw [sample] at p
  have z := p.exposed
  have eq : applyAll false (before i)=true := by
    rw [before,applyAll,unchanged]
    rfl
  rw [eq] at z
  refine ⟨z.1,?_,?_,?_⟩
  · rw [tickAt,show duration (before i).length+782+48=duration (before i).length+830 by omega]
    exact z.2
  · refine ⟨_,(p.correct _).mpr ⟨rfl,?_⟩⟩
    rw [append,eq,applyAll,after,unchanged]
    rfl
  intro t h
  have a := ((p.test (by rfl) _).mp h).2
  rw [after,unchanged] at a
  exact Bool.false_ne_true a

end Rule30.HiddenTile.Buffer
