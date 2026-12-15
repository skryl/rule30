import Rule30.CyclicBankPass

/-! The cyclic tag program (11,00). The input block for a bank record
is either X0 or 0X. Appendant generation and reprocessing are verified
against the ordinary one-bit-at-a-time CTS transition. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

open CTS

def program : Program :=
  ⟨2,by decide,fun i => if i.val=0 then [true,true] else [false,false]⟩

abbrev beginTape (w : List Bool) := initial program w
abbrev move (c : Config program) (n : Nat) := iterateSource next c n

theorem move.join (c : Config program) (n m : Nat) :
    move c (n+m)=move (move c n) m := by
  induction n generalizing c with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [Nat.succ_add]
    exact ih (next c)

theorem pair (a b : Bool) (v : List Bool) :
    move (beginTape (a::b::v)) 2=beginTape (v++act a b) := by
  cases a <;> cases b <;>
    simp [move,iterateSource,beginTape,initial,CTS.next,program,act,List.append_assoc]

theorem sweep {α : Type} (data append : α → List Bool)
    (h : ∀ r v, move (beginTape (data r ++ v)) (data r).length=beginTape (v++append r))
    (w : List α) (v : List Bool) :
    move (beginTape (w.flatMap data ++ v)) (w.flatMap data).length=
      beginTape (v ++ w.flatMap append) := by
  induction w generalizing v with
  | nil => simp [move,iterateSource]
  | cons r w ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,move.join,
      List.append_assoc,h,List.append_assoc,ih,List.append_assoc]

def block (r : Record) := [r.present && r.high,r.present && !r.high]
def source (w : List Record) := w.flatMap block

theorem firstRound (w : List Record) :
    move (beginTape (source w)) (source w).length=beginTape (w.flatMap emit) := by
  have h (r : Record) (v : List Bool) :
      move (beginTape (block r ++ v)) (block r).length=beginTape (v ++ emit r) := by
    rw [block,List.cons_append,List.cons_append,List.nil_append]
    change move _ 2=_
    rw [pair]
    rcases r with ⟨x,y⟩
    cases x <;> cases y <;> rfl
  simpa [source] using sweep block emit h w []

theorem secondRound (w : List Record) :
    move (beginTape (w.flatMap emit)) (w.flatMap emit).length=beginTape (w.flatMap again) := by
  have h (r : Record) (v : List Bool) :
      move (beginTape (emit r ++ v)) (emit r).length=beginTape (v ++ again r) := by
    rw [again,emit]
    cases r.present
    · change beginTape v=beginTape (v++[])
      rw [List.append_nil]
    exact pair r.high r.high v
  simpa using sweep emit again h w []

theorem constantRound (w : List Record) :
    move (beginTape (w.flatMap again)) (w.flatMap again).length=beginTape (w.flatMap again) := by
  have p (v : List Bool) :
      move (beginTape (true::true::false::false::v)) 4=
        beginTape (v ++ [true,true,false,false]) := by
    rw [show (4:Nat)=2+2 by decide,move.join,pair]
    change move (beginTape (false::false::(v++[true,true,false,false]))) 2=_
    rw [pair]
    change beginTape ((v++[true,true,false,false])++[])=_
    rw [List.append_nil]
  have h (r : Record) (v : List Bool) :
      move (beginTape (again r ++ v)) (again r).length=beginTape (v ++ again r) := by
    rcases r with ⟨x,y⟩
    cases x <;> cases y
    all_goals first | exact p v | change beginTape v=beginTape (v++[]);rw [List.append_nil]
  simpa using sweep again again h w []

/-- First two complete tape generations, read on two interleaved
stationary streams throughout the same interval. -/
theorem rounds (w : List Record) (n : Nat) :
    let t := 272*(w.length+1)+n
    let a := stream receive (seed w) 0 t
    let b := stream second (seed w) 0 t
    move (beginTape (source w)) (source w).length=beginTape a ∧
    move (beginTape a) a.length=beginTape b ∧
    move (beginTape b) b.length=beginTape b := by
  dsimp only
  rw [complete,second.complete]
  exact ⟨firstRound w,secondRound w,constantRound w⟩

end Rule30.CyclicBank
