import Rule30.QuickStopBinaryOutcome

/-! Three productive tapes. After four commands each returns
to the same phase and tape at least every four commands. The
unmarked phase writes 10 on the first odd command in each block. -/
namespace Rule30.Quick.Stop.Free.Port.Pairs
open Rotor.Front.Pair.Compass.Queue
open CTS (halted)
open Flare.Focus.Path (state plus)

variable (s : Tape)

theorem cycle (h : busy s=true) (n i : Nat) :
    current s (4+4*n+i)=current s (4+i) := by
  have g : current s (4+4)=current s 4 := by
    cases s with
    | empty => contradiction
    | four b c => contradiction
    | five b c d =>
      cases b <;> cases c <;> cases d <;> first | contradiction | rfl
  induction n generalizing i with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ n ih =>
    rw [show 4+4*(n+1)+i=4+4*n+(4+i) by omega,ih,←Nat.add_assoc]
    rw [current,Flare.Focus.Path.state,Flare.Focus.Path.state,plus _ (4+4),plus _ 4 i]
    exact congrArg (fun u => iterateSource CTS.next u i) g

theorem alive (h : busy s=true) (i : Nat) :
    ¬halted (current s i) ∧ ¬target.marked (current s i) := by
  have g : ∀ j : Fin 8,
      ¬halted (current s j.val) ∧ ¬target.marked (current s j.val) := by
    unfold halted Plan.Target.marked
    cases s with
    | empty => contradiction
    | four b c => contradiction
    | five b c d =>
      cases b <;> cases c <;> cases d <;> first | contradiction | decide +kernel
  by_cases l : i<8
  · exact g ⟨i,l⟩
  have q := cycle s h ((i-4)/4) ((i-4)%4)
  rw [show 4+4*((i-4)/4)+(i-4)%4=i by omega] at q
  rw [q]
  exact g ⟨_,by omega⟩

theorem repeatMoves {i : Nat} (h : Flare.Focus.Path.live program (tape s) (i+1)) :
    let q := clock s
    let u := stamp s i
    let v := stamp s (i+1)
    Binary.parse q 2 (q.row u) i (current s i).tape=true ∧
      (∀ t,Binary.Move q [0,2] (q.row u) t ↔ t=v-u) ∧ 0<v-u := by
  obtain ⟨_,p,t,l,r,g,_⟩ := Binary.move (loaded s) rfl h
  dsimp only
  rw [stamp,←g,Nat.add_sub_cancel_left]
  exact ⟨p,r,l⟩

theorem productive (h : busy s=true) (n : Nat) :
    let i := 4+4*n+1
    let q := clock s
    let u := stamp s i
    let v := stamp s (i+1)
    ∃ w,(current s i).tape=true::w ∧ (current s (i+1)).tape=w++[true,false] ∧
      Binary.parse q 2 (q.row u) i (true::w)=true ∧
      (∀ t,Binary.Move q [0,2] (q.row u) t ↔ t=v-u) ∧ 0<v-u := by
  have f := repeatMoves s (i:=4+4*n+1) (fun j _ => (alive s h j).1)
  have v : ∃ w,(current s 5).tape=true::w ∧ (current s 6).tape=w++[true,false] := by
    cases s with
    | empty => contradiction
    | four b c => contradiction
    | five b c d =>
      cases b <;> cases c <;> cases d <;>
        first | contradiction | exact ⟨[false],rfl,rfl⟩ | exact ⟨[false,true,false],rfl,rfl⟩
  obtain ⟨w,x,y⟩ := v
  have p : (current s (4+4*n+1)).tape=true::w := by rw [cycle s h];exact x
  have l : (current s (4+4*n+1+1)).tape=w++[true,false] := by
    rw [Nat.add_assoc,cycle s h];exact y
  exact ⟨w,p,l,by rw [←p];exact f.1,f.2⟩

theorem unbounded (h : busy s=true) (t : Nat) : ∃ k,t<stamp s (4+4*k+1) := by
  have l (i : Nat) : i≤stamp s i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have z := (repeatMoves s (i:=i) (fun j _ => (alive s h j).1)).2.2
      omega
  exact ⟨t,Nat.lt_of_lt_of_le (by omega) (l _)⟩

end Rule30.Quick.Stop.Free.Port.Pairs
