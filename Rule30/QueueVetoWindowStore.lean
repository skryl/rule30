import Rule30.QueueVetoWindowBlocks

/-! Every label bit is rewritten twice. These writes preserve
all the data beyond the decision, making the launch age depend
injectively on the entire input, even when the decision agrees. -/
namespace Rule30.QueueVeto.Window
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
open Parity (total odd bit)
set_option maxRecDepth 8192

def saved (b : Bool) : Tiles :=
  if b then [.recur]++List.replicate 16 .low++List.replicate 3 .blank
  else [.low,.low,.one,.one,.one,.one,.low,.low]++List.replicate 12 .blank
def second (b : Bool) : Tiles := if b then [.recur,.blank,.blank,.blank,.blank]
  else [.low,.low,.low,.low,.blank]
def finalTile (b : Bool) : Tile := if b then .recur else .blank
def save (w : Word) := w.flatMap saved
def again (w : Word) := w.flatMap second
def items (w : Word) := w.map finalTile
def data (w : Word) := read (items w)

theorem readAppend (u v : Tiles) : read (u++v)=read u++read v := List.flatMap_append
theorem emitAppend (u v : Tiles) : emit (u++v)=emit u++emit v := List.flatMap_append

theorem sizes (w : Word) : (save w).length=20*w.length ∧
    (again w).length=5*w.length ∧ (items w).length=w.length := by
  induction w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b w ih =>
    rw [show save (b::w)=saved b++save w from rfl,
      show again (b::w)=second b++again w from rfl,
      show items (b::w)=finalTile b::items w from rfl,
      List.length_append,List.length_append,List.length_cons,List.length_cons]
    have p : (saved b).length=20 := by cases b <;> rfl
    have q : (second b).length=5 := by cases b <;> rfl
    omega

theorem store (w : Word) : emit (save w)=read (again w) ∧ emit (again w)=data w := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    have h : emit (saved b)=read (second b) := by cases b <;> rfl
    have k : emit (second b)=text (finalTile b) := by cases b <;> rfl
    rw [show save (b::w)=saved b++save w from rfl,
      show again (b::w)=second b++again w from rfl,
      show data (b::w)=text (finalTile b)++data w from rfl,
      emitAppend,readAppend,emitAppend,h,k,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem word (w : Word) (b : Bool) :
    data (b::w)=false::false::false::b::data w := by cases b <;> rfl

theorem kept {v w : Word} (e : data v=data w) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w
    · rfl
    rw [word] at e;contradiction
  | cons a v ih =>
    cases w with
    | nil => rw [word] at e;contradiction
    | cons b w =>
      rw [word,word] at e
      simp only [List.cons.injEq,true_and] at e
      rw [e.1,ih e.2]

theorem dim (w : Word) : (data w).length=4*w.length := by
  rw [data,length,(sizes w).2.2]

theorem preserved (w : Word) :
    emit (items w)=read (List.replicate (total w) .recur) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [show emit (items (a::w))=reply (finalTile a)++emit (items w) from rfl,ih,total]
    cases a
    · rw [Bool.toNat_false,Nat.zero_add];rfl
    rw [Bool.toNat_true,Nat.add_comm,List.replicate_succ];rfl

end Rule30.QueueVeto.Window
