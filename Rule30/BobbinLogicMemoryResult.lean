import Rule30.BobbinLogicMemoryProgram

/-! The complete binary source. Both successor states may be chosen
independently. The payload is independent of the delay and the
position of the edited bit is independent of the payload. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Memory
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def seed (t : Nat) (x y : State) (b : Bool) := tape (timer t) t b (program x y)

theorem bit (t : Nat) (x y : State) :
    ∃a c : Word,a.length=5*(timer t).length+(if t%2=0 then 2 else 1) ∧
    ∀b,seed t x y b=a++b::c :=
  oneBit _ _ _

theorem physical (t : Nat) (x y : State) (b : Bool) : FirstLow (seed t x y b) t :=
  low (armed t) _ _

theorem dormant (t i : Nat) (l : i≤t) :
    ∃v,∀x y b,let w := seed t x y b
      read w (stamp w i)=state v (t-i) (select b (program x y)) := by
  obtain ⟨v,_,h⟩ := (armed t).before i l
  refine ⟨v,?_⟩
  intro x y b
  dsimp only [seed]
  rw [Fifo.exact,install,h]

theorem emitted (t : Nat) (x y : State) (b : Bool) :
    let w := seed t x y b
    read w (stamp w (t+1))=⟨3,middle (select b (program x y))++[0,1]⟩ ∧
      read w (stamp w (t+2))=branch (payload x y) b := by
  dsimp only [seed]
  rw [Fifo.exact,Fifo.exact,install,launched,selected]
  exact ⟨rfl,rfl⟩

theorem run (t : Nat) (x y : State) (b : Bool) (n : Nat) :
    let w := seed t x y b
    read w (stamp w (t+8+n))=turns (if b then y else x) n ∧
    line source w (stamp w (t+8+n+1))=children (turns (if b then y else x) n).ones := by
  dsimp only [seed]
  rw [stamp,produced,Fifo.exact,install,turns.add,result]
  exact ⟨rfl,rfl⟩

theorem halt (t : Nat) (x y : State) (b : Bool) :
    (∃i,line source (seed t x y b) i=[]) ↔ drains (if b then y else x) := by
  rw [Fifo.halt,seed,install,Depth.drop _ (t+8),result]

theorem keyed (p : Digit) (s : State) :
    (Exact.key p s).length≤5*s.ones.length+4 := by
  rw [Exact.key,middle,List.length_map];exact Fifo.cost ..

theorem packet.bound (a b : Tape) :
    (packet a b).length≤54*a.length+50*b.length := by
  have f (u : Tape) : (u.flatMap left).length≤54*u.length := by
    induction u with
    | nil => exact Nat.le_refl _
    | cons d u h =>
      have z := (show ∀i : Digit,(left i).length≤54 by decide) d
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have g (u : Tape) : (u.flatMap right).length≤50*u.length := by
    induction u with
    | nil => exact Nat.le_refl _
    | cons d u h =>
      have z := (show ∀i : Digit,(right i).length≤50 by decide) d
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  rw [packet,List.length_append]
  exact Nat.add_le_add (f _) (g _)

theorem program.bound (x y : State) :
    (program x y).length≤6750*x.ones.length+6250*y.ones.length+12484 := by
  have a := Fifo.cost 3 1 (payload x y)
  have b := packet.bound (first x) (second y)
  have c : (first x).length≤5*(Exact.key 3 x).length+4 := keyed 3 _
  have d : (second y).length≤5*(Exact.key 3 ⟨y.write+4,y.ones⟩).length+4 := keyed 0 _
  have e := keyed 3 x
  have f : (Exact.key 3 ⟨y.write+4,y.ones⟩).length≤5*y.ones.length+4 := keyed 3 _
  change (payload x y).length≤_ at b
  change (program x y).length≤_ at a
  omega

theorem bound (t : Nat) (x y : State) (b : Bool) :
    (seed t x y b).length≤300*((t+2)/2)^3+33750*x.ones.length+31250*y.ones.length+62431 := by
  rw [seed,size]
  have a := timer.length t
  have c := program.bound x y
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Memory
