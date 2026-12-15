import Rule30.ForwardLoomPostingCommon

/-! Every remaining token, including the trailing delimiter,
is appended in a separate real production before the selected
head is read. -/
namespace Rule30.SparseTag.Posting
open Lift (space)
open Depth (Walk)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)

def lane : Token → Nat
  | some true => 0
  | some false => 1
  | none => 3

def Wrote (s : State) (a : Token) :=
  ∃ v,s.tape=true::v ∧ program.rules s.phase=token a ∧
    (CTS.next s).tape=v++token a

theorem acts (a : Token) (v : Bits) :
    Wrote (At (atPhase 7 (token a++v)) (lane a)) a := by
  cases a with
  | none => exact ⟨[false,false,false]++v,rfl,rfl,rfl⟩
  | some b =>
    cases b
    · exact ⟨[false,false,false,false,false]++v,rfl,rfl,rfl⟩
    exact ⟨[false,false,false,false,false,false]++v,rfl,rfl,rfl⟩

variable (d : Nat) (xs : Line)

def position (p : Line) (a : Token) := prior d xs+(14*(p.length+3)+7)+lane a

theorem produce (b : Bool) (p v : Line) (a : Token) (h : Books.tail xs=p++a::v) :
    Wrote (state program (Select.raw (d+1) xs b) (position d xs p a)) a := by
  let y := Select.lead++(some b::p)
  let u := space y++[some true]
  have step : Pass 0 u 7 y False := by simpa using app (Lift.shrinks y) Depth.first
  have e : space (Select.line xs b)=u++(a::space v) := by
    rw [Select.lineEq,h]
    change space (Select.lead++some b::(p++a::v))=_
    simp [space,u,y]
  have f := initial d xs b
  rw [e,stream_append] at f
  have z := f.compose (Walk.sweep step (stream (a::space v)))
  have l : (stream u).length=14*(p.length+3)+7 := by
    rw [lineSize,show u=Lift.raise 1 y++[some true] from rfl,
      List.length_append,Lift.width,show y=Select.lead++(some b::p) from rfl,
      List.length_append,List.length_cons,show Select.lead.length=2 from rfl]
    simp;omega
  rw [l] at z
  rw [position,state,Focus.Path.plus,←At,←At,z.1,show stream (a::space v)=token a++stream (space v)
    from rfl,List.append_assoc]
  exact acts ..

theorem within (p v : Line) (a : Token) (h : Books.tail xs=p++a::v) :
    ready d xs≤position d xs p a ∧ position d xs p a+1≤Select.base (d+1) xs := by
  have e := congrArg List.length h
  rw [Books.tail,List.length_append,List.length_append,List.length_cons] at e
  have l : lane a≤3 := by cases a with
    | none => decide
    | some b => cases b <;> decide
  rw [(times d xs).2.1]
  unfold position ready writes
  simp at e
  omega

end Rule30.SparseTag.Posting
