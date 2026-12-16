import Rule30.CanalWedgeSource
import Rule30.CopperPrismCalendar

namespace Rule30.Coupler.Wedge.Drain
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open DoubleTape (Returns)
open Copper
open Copper.Pad (program)
open Copper.Loop (pairs token sizePairs Setup)
open Pulse (Word)
open Queue.Binary (age body elapsed)
open Queue.Flare.Focus.Path (live state plus successor)
set_option maxRecDepth 6000
set_option Elab.async false

/-! The same full pass on every label. While flushing the
original tokens it generates arbitrarily many new tokens too. -/
variable (n : Nat) (l : Label)

theorem sizes : (code l).length=28 ∧ scan false (code l)=(false,fields l) := by
  obtain ⟨a,b,c,d⟩ := l
  cases a <;> cases b <;> cases c <;> cases d <;> exact ⟨rfl,rfl⟩

theorem size : (tape n l).length=count n := by
  rw [tape,List.length_append,List.length_append,(sizes l).1,sizePairs]
  rfl

theorem keep (j : Nat) : scan false (pairs j)=(false,pairs j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pairs,scan,scan]
    change ((scan false (pairs j)).1,token++([]++(scan false (pairs j)).2))=_
    rw [ih];rfl

theorem generated : current n l (count n)=cfg true (written n l) := by
  change iterateSource CTS.next (cfg false (tape n l)) _=_
  rw [←size n l,complete,tape,join,join,(sizes l).2]
  simp [keep,scan,emit,written]

theorem after (j : Nat) (h : j≤rounds n) :
    current n l (28+2*j)=
      cfg false (pairs (rounds n-j)++false::(fields l++pairs j)) := by
  have p : pairs (rounds n)=pairs j++pairs (rounds n-j) := by
    have add (a b : Nat) : pairs (a+b)=pairs a++pairs b := by
      induction a with
      | zero => simp [pairs]
      | succ a ih =>
        rw [Nat.succ_add,pairs,ih,pairs];rfl
    rw [←add,Nat.add_sub_of_le h]
  have d : tape n l=(code l++pairs j)++(pairs (rounds n-j)++[false]) := by
    rw [tape,p]
    simp [List.append_assoc]
  change iterateSource CTS.next (cfg false (tape n l)) _=_
  rw [d,show 28+2*j=(code l++pairs j).length by
    rw [List.length_append,(sizes l).1,sizePairs],passage,join,(sizes l).2]
  simp [keep,List.append_assoc]

theorem puts (j : Nat) (h : j<rounds n) :
    let u := pairs (rounds n-(j+1))++false::(fields l++pairs j)
    current n l (28+2*j)=Pad.first (true::false::u) ∧
    current n l (28+2*j+1)=Pad.second (false::u++token) := by
  dsimp only
  rw [current,successor,←current,after n l j (by omega),
    show rounds n-j=rounds n-(j+1)+1 by omega,pairs]
  simp [cfg,Pad.first,Pad.second,Pad.target,program,CTS.initial,CTS.next,token]

theorem alive : live program (tape n l) (count n+1) := by
  intro i h u
  have e : CTS.halted (current n l i) := u
  have g : CTS.halted (current n l (count n)) := by
    rw [show count n=i+(count n-i) by omega,current,state,plus]
    change CTS.halted (Siren.after (current n l i) _)
    rw [Siren.freeze e]
    exact e
  rw [generated] at g
  exact List.cons_ne_nil _ _ g

end Rule30.Coupler.Wedge.Drain
