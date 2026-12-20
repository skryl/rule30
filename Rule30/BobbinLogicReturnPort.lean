import Rule30.BobbinLogicReturn

/-! A fixed command port on the binary tape. The unmodified waiting
orbit restores the entire tape and its starting phase every two
sweeps. The release orbit has a single additional high at index 23. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return
open HiddenTile.Ivy.Fifo (Word line)
open Exact (passes)
set_option Elab.async false

def body (x y : State) (b : Bool) := bank b (key x) ++ bank (!b) (key y)

def front : Word := [true,false,false,false,false,true,false,false,false,false,
  true,false,false,false,false,true,false,false,false,false,true,false,false]

def pageTape (x y : State) (b pulse : Bool) : Word :=
  front ++ pulse :: false :: Energy.literal 0 (body x y b)

theorem port (x y : State) (b : Bool) :
    ∃a c : Word,a.length=23 ∧ ∀d,pageTape x y b d=a++d::c := ⟨_,_,rfl,fun _ => rfl⟩

theorem closed (x y : State) (b : Bool) :
    pageTape x y b false=Energy.literal 0 (page x y b) := by
  simp only [pageTape,page,body,Energy.literal,List.flatMap_append,List.append_assoc]
  rfl

theorem pageBorn (x y : State) (b : Bool) :
    children (page x y b)=pageTape x y (!b) false := by
  have h (q : Bool) (u : Word) :
      children (bank q u)=(bank (!q) u).flatMap Gate.slot := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      simp only [bank,List.flatMap_cons,children,List.flatMap_append] at ih ⊢
      rw [ih]
      cases q <;> cases a <;> rfl
  have e (u v : Tape) : children (u++v)=children u++children v :=
    List.flatMap_append
  rw [closed,page,page,e,e,h,h,Bool.not_not,Energy.literal,
    List.flatMap_append,List.flatMap_append,show List.replicate (0 : Digit).val false=[] by rfl,
    List.append_nil]
  rfl

theorem scanAt (x y : State) (b : Bool) :
    scan 0 (pageTape x y b true)=⟨0,header++[3]++body x y b⟩ := by
  rw [pageTape,show front++true::false::Energy.literal 0 (body x y b)=
    (front++[true,false])++Energy.literal 0 (body x y b) by simp,
    scan.append,show scan 0 (front++[true,false])=⟨0,header++[3]⟩ by rfl]
  change pre _ (scan 0 (Energy.literal 0 _))=_
  rw [Energy.install]
  rfl

theorem release (x y : State) (b : Bool) :
    turns (scan 0 (pageTape x y b true)) 6=if b then y else x := by
  have e : passes 1 5 (body x y b) (Exact.key 1 (if b then y else x))=true := by
    have f := ((paired (key x)).join (paired (key y)).reverse).2.2
    rw [List.append_nil,List.nil_append] at f
    cases b
    · exact f.1
    exact f.2
  obtain ⟨c,h⟩ := (Exact.passes.cons ..).mp e
  have r := Exact.passes.join (show passes 1 4 header []=true by decide) h
  have start (s : State) : turns s 5=turns (turn s) 4 := turns.add s 1 4
  rw [scanAt,turns,start]
  change turn (turns (send 0 (header++[3]++body x y b)) 4)=_
  rw [send.append,show send 0 (header++[3])=⟨1,header⟩ by rfl]
  change turn (turns ⟨(send 1 (body x y b)).write,header++(send 1 (body x y b)).ones⟩ 4)=_
  rw [c,Exact.passes.turn r]
  exact Exact.unlock _ _

theorem ready (x y : State) (b : Bool) (n : Nat) :
    line source (pageTape x y b false) (stamp (pageTape x y b false) n)=
      pageTape x y (if n%2=0 then b else !b) false := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [stamp,produced,Fifo.exact,closed,Energy.install,waiting,pageBorn]
    rcases show n%2=0 ∨ n%2=1 by omega with h|h
    · rw [if_pos h,if_neg (show (n+1)%2≠0 by omega)]
    rw [if_neg (show n%2≠0 by omega),if_pos (show (n+1)%2=0 by omega),Bool.not_not]

theorem future (x y : State) (b : Bool) (n : Nat) :
    let w := pageTape x y b true
    read w (stamp w (6+n))=turns (if b then y else x) n ∧
    line source w (stamp w (6+n+1))=children (turns (if b then y else x) n).ones := by
  dsimp only
  rw [stamp,produced,Fifo.exact,turns.add,release]
  exact ⟨rfl,rfl⟩

theorem halt (x y : State) (b d : Bool) :
    (∃t,line source (pageTape x y b d) t=[]) ↔ d=true ∧ drains (if b then y else x) := by
  rw [Fifo.halt]
  cases d
  · rw [closed,Energy.install]
    simp [live]
  rw [Depth.drop _ 6,release]
  simp

end Rule30.ForwardLoom.Bobbin.Fifo.Return
