import Rule30.ForwardLoomBobbinCompare
import Rule30.BobbinLogicEnergyResult

/-! Two independent stacks on the original five-appendant source.
Their facing markers add modulo five. Equal bits pop both stacks.
The two orders of disagreement leave distinct persistent alphabets. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def West (d : Digit) := d=0 ∨ d=2
def East (d : Digit) := d=2 ∨ d=3 ∨ d=4
def Over (p : Digit → Prop) (w : Tape) := ∀d∈w,p d

instance (d : Digit) : Decidable (West d) := by unfold West;infer_instance
instance (d : Digit) : Decidable (East d) := by unfold East;infer_instance

theorem Over.join {p : Digit → Prop} {u v : Tape} (a : Over p u) (b : Over p v) :
    Over p (u++v) := by
  intro d h
  rcases List.mem_append.mp h with h|h
  · exact a d h
  exact b d h

def westCode (d : Digit) : Tape := if d=0 then [2,2,0,2,2,2] else [2,2,2,2,0,2]
def westMiddle (d : Digit) : Tape := if d=0 then [3,3,2,3,3,3] else [3,3,3,3,2,3]
def eastCode (d : Digit) : Tape :=
  if d=2 then [3,3,2,3,3,3] else if d=3 then [3,3,3,3,2,3] else [3,3,3,2,3,3]
def eastMiddle (d : Digit) : Digit := if d=2 then 0 else if d=3 then 2 else 1

def shift (q d : Digit) : Digit := q+3+d

def westMark : Bool → Tape | false => [] | true => [2,2]
def eastMark : Bool → Tape | false => [] | true => [2,2,2]

def west : Word → Tape
  | [] => [2]
  | a::x => (west x).flatMap westCode ++ westMark a

def east : Word → Tape
  | [] => [2]
  | b::y => eastMark b ++ (east y).flatMap eastCode

def board (x y : Word) : State := ⟨2,west x++east y⟩
def tag (a b : Bool) := westMark a ++ eastMark b
def select (a b : Bool) : Digit := if a=b then 2 else if a then 4 else 0

theorem westOK (x : Word) : Over West (west x) := by
  cases x with
  | nil => simp [Over,west,West]
  | cons a x =>
    rw [west]
    apply Over.join
    · intro d h
      obtain ⟨z,_,r⟩ := List.mem_flatMap.mp h
      exact (show ∀t d,d∈westCode t → West d by decide) z d r
    cases a <;> simp [Over,westMark,West]

theorem eastOK (y : Word) : Over East (east y) := by
  cases y with
  | nil => simp [Over,east,East]
  | cons b y =>
    rw [east]
    apply Over.join
    · cases b <;> simp [Over,eastMark,East]
    intro d h
    obtain ⟨z,_,r⟩ := List.mem_flatMap.mp h
    exact (show ∀t d,d∈eastCode t → East d by decide) z d r

theorem two (x : Word) : (2:Digit)∈west x := by
  induction x with
  | nil => exact List.mem_cons_self ..
  | cons a x ih =>
    rw [west]
    exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨2,ih,by decide⟩))

theorem westRows {u : Tape} (h : Over West u) :
    send 2 (u.flatMap westCode)=⟨2,u.flatMap westMiddle⟩ ∧
    send 2 (u.flatMap westMiddle)=⟨2,u⟩ := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons d u ih =>
    have e : send 2 (westCode d)=⟨2,westMiddle d⟩ ∧ send 2 (westMiddle d)=⟨2,[d]⟩ := by
      rcases h d (List.mem_cons_self ..) with rfl|rfl <;> exact ⟨rfl,rfl⟩
    obtain ⟨l,r⟩ := ih (fun t g => h t (List.mem_cons_of_mem _ g))
    rw [List.flatMap_cons,List.flatMap_cons,send.append,send.append 2 (westMiddle d),e.1,e.2]
    simp only [l,r,pre]
    exact ⟨True.intro,rfl⟩

theorem eastRows {v : Tape} (h : Over East v) (q : Digit) :
    send 2 (v.flatMap eastCode)=⟨2,v.map eastMiddle⟩ ∧
    send q (v.map eastMiddle)=⟨q,v.map (shift q)⟩ := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons d v ih =>
    have e : send 2 (eastCode d)=⟨2,[eastMiddle d]⟩ ∧
        send q [eastMiddle d]=⟨q,[shift q d]⟩ :=
      (show ∀d q,East d → send 2 (eastCode d)=⟨2,[eastMiddle d]⟩ ∧
          send q [eastMiddle d]=⟨q,[shift q d]⟩ by decide) d q (h d (List.mem_cons_self ..))
    obtain ⟨l,r⟩ := ih (fun t g => h t (List.mem_cons_of_mem _ g))
    rw [List.flatMap_cons,List.map_cons,List.map_cons,send.append,e.1]
    change pre [eastMiddle d] (send 2 _)=_ ∧ send q ([eastMiddle d]++v.map eastMiddle)=_
    rw [send.append,e.2,l]
    exact ⟨rfl,congrArg (pre [shift q d]) r⟩

theorem pop (a b : Bool) (x y : Word) :
    turns (board (a::x) (b::y)) 2=
      ⟨select a b,west x++(east y).map (shift (select a b))⟩ := by
  obtain ⟨l,r⟩ := westRows (westOK x)
  obtain ⟨u,v⟩ := eastRows (eastOK y) (select a b)
  have t : send 2 (tag a b)=⟨2,(tag a b).map (fun _ => 3)⟩ := by cases a <;> cases b <;> rfl
  have k : send 2 ((tag a b).map (fun _ => 3))=⟨select a b,[]⟩ := by
    cases a <;> cases b <;> rfl
  have f : turn (board (a::x) (b::y))=
      ⟨2,(west x).flatMap westMiddle++((tag a b).map (fun _ => 3)++(east y).map eastMiddle)⟩ := by
    rw [board,west,east,List.append_assoc,←List.append_assoc (westMark a)]
    change send 2 (_++(tag a b++_))=_
    rw [send.append,l]
    change pre _ (send 2 (tag a b++_))=_
    rw [send.append,t]
    exact congrArg (pre _) (congrArg (pre _) u)
  change turn (turn (board (a::x) (b::y)))=_
  rw [f]
  change send 2 (_++(_++_))=_
  rw [send.append,r]
  change pre _ (send 2 (_++_))=_
  rw [send.append,k]
  exact congrArg (pre _) (congrArg (pre []) v)

theorem same (a : Bool) (x y : Word) :
    turns (board (a::x) (a::y)) 2=board x y := by
  rw [pop,show select a a=2 by simp [select],show shift 2=id by funext i;decide +revert,
      List.map_id]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror
