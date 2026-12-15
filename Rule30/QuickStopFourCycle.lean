import Rule30.QuickStopFourOutcome

/-! The negative input 010 returns to the same configuration
after two commands. Each pair of commands writes another 10.
Every visit and every wait are checked on the physical orbit. -/
namespace Rule30.Quick.Stop.Free.Port.Loop
open Rotor.Front.Pair.Compass.Queue
open CTS (next halted)
open Flare.Focus.Path (live)
open Four (elapsed)

def branch := Tape.triple false true false

theorem cycle (k : Nat) :
    current branch (2*k)=current branch 0 ∧
    current branch (2*k+1)=current branch 1 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have e : current branch (2*(k+1))=current branch 0 := by
      rw [show 2*(k+1)=2*k+1+1 by omega,current,Flare.Focus.Path.successor]
      change CTS.next (current branch (2*k+1))=_
      rw [ih.2]
      rfl
    refine ⟨e,?_⟩
    rw [current,Flare.Focus.Path.successor]
    change CTS.next (current branch (2*(k+1)))=_
    rw [e]
    rfl

theorem alive (i : Nat) :
    ¬halted (current branch i) ∧ ¬target.marked (current branch i) := by
  rcases show i=2*(i/2) ∨ i=2*(i/2)+1 by omega with h|h
  · rw [h,(cycle _).1]
    unfold halted Plan.Target.marked
    decide +kernel
  rw [h,(cycle _).2]
  unfold halted Plan.Target.marked
  decide +kernel

theorem repeatMoves (s : Tape) {i : Nat} (h : Flare.Focus.Path.live program (tape s) (i+1)) :
    let q := clock s
    let u := elapsed program (tape s) i
    let v := elapsed program (tape s) (i+1)
    Four.parse q (q.row u) i (current s i).tape=true ∧
      (∀ t,Four.Move q [0,2] (q.row u) t ↔ t=v-u) ∧
      stamp s (i+1)=stamp s i+q.P*(v-u) ∧ 0<v-u := by
  obtain ⟨_,p,t,l,r,g,_⟩ := Four.move (loaded s) rfl h
  dsimp only
  rw [←g,Nat.add_sub_cancel_left]
  refine ⟨p,r,?_,l⟩
  rw [stamp,stamp,←g,Nat.mul_add]
  rfl

theorem productive (k : Nat) :
    let q := clock branch
    let u := elapsed program (tape branch) (2*k)
    let v := elapsed program (tape branch) (2*k+1)
    let w := elapsed program (tape branch) (2*k+2)
    Four.parse q (q.row u) (2*k) [false,true,false]=true ∧
    Four.parse q (q.row v) (2*k+1) [true,false]=true ∧
    Four.parse q (q.row w) (2*k+2) [false,true,false]=true ∧
    (∀ t,Four.Move q [0,2] (q.row u) t ↔ t=v-u) ∧
    (∀ t,Four.Move q [0,2] (q.row v) t ↔ t=w-v) ∧ 0<v-u ∧ 0<w-v := by
  have f (i : Nat) := repeatMoves branch (i:=i) (fun j _ => (alive j).1)
  obtain ⟨p,a,_,g⟩ := f (2*k)
  obtain ⟨r,b,_,h⟩ := f (2*k+1)
  have z := (f (2*k+2)).1
  rw [(cycle k).1] at p
  rw [(cycle k).2] at r
  have e : current branch (2*k+2)=current branch 0 :=
    by rw [show 2*k+2=2*(k+1) by omega,(cycle _).1]
  rw [e] at z
  exact ⟨p,r,z,a,b,g,h⟩

theorem later (i j : Nat) (h : i<j) : stamp branch i<stamp branch j :=
  Nat.mul_lt_mul_of_pos_left (Four.earlier (loaded branch) rfl
    (fun k _ => (alive k).1) h) (by decide)

theorem unbounded (t : Nat) : ∃ k,t<stamp branch (2*k) := by
  have h (i : Nat) : i≤stamp branch i := by
    induction i with
    | zero => omega
    | succ i ih => have z := later i (i+1) (by omega);omega
  exact ⟨t+1,Nat.lt_of_lt_of_le (by omega) (h _)⟩

end Rule30.Quick.Stop.Free.Port.Loop
