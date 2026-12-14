import Rule30.DuetAutomaton

/-!
An immediate timed readout, without the long stationary detector guard.
The far left agrees with the period-155 wall in the same absolute phase.
For words of equal length, all operands and all visits have identical
space-time coordinates. The program can use either gate in each pair
independently of the other.
-/
namespace Rule30.Watched.Control.Motion.Duet.Sync
open FeedRail

def row (fs : List Map) (i : State) (z : Nat) :=
  start (prepare fs) (Control.ground 0) (literal i z)

def address (n : Nat) := 60+1056*n

theorem initial (fs : List Map) (i : State) (z : Nat) :
    let x := row fs i z
    let n := address fs.length
    x (↑n+2)=first i ∧ x (↑n+25)=second i := by
  dsimp only
  rw [row,start,shift,shift,(prep fs).1,address,show ∀ i j : Int,i+j-i=j by intros;omega,
    show ∀ i j : Int,i+j-i=j by intros;omega]
  exact operands i z

theorem reads (f g : List Map) (i : State) (z : Nat) :
    let y := run (row (f++g) i z) (ticks f.length)
    let k : Int := ↑(1056*g.length : Nat)
    y (k+4)=first (compute f i) ∧ y (k+36)=second (compute f i) := by
  dsimp only
  rw [row,ticks,run_add,prepare,←init_size.2,part (prime i z).1]
  exact cycle (prime i z).2 f g _

theorem same_left (fs : List Map) (i : State) (z j : Nat)
    (hj : 155*(6*(ticks fs.length/10))≤j) :
    row fs i z (-↑j)=Control.ground 0 j := by
  have w : Ground (Control.ground 0) 0 := fun _ => rfl
  have d : time (prepare fs)=ticks fs.length := (prep _).2
  have t : time (prepare fs)%10=0 := by rw [d,ticks];omega
  have p := Motion.fixed w (prepare fs) (by omega)
  have b : width (prepare fs)+186*(time (prepare fs)/2)+0=
      width (prepare fs)+155*(6*(ticks fs.length/10)) := by
    rw [←d]
    omega
  rw [b] at p
  exact FeedRail.aligned p hj

theorem same_right (fs : List Map) (i : State) (z : Nat) (j : Int)
    (hj : ↑(address fs.length)+1+↑(literal i z).log2<j) :
    row fs i z j=false := by
  rw [row,start,shift,(prep fs).1,build]
  unfold address at hj
  rw [if_neg (by omega)]
  exact short _ _ (by omega)

theorem step_pair (f r : List Map) (g h : Nat) (i : State) (z : Nat) :
    let y := run (row (f++gates g h::r) i z) (ticks (f.length+1))
    let k : Int := ↑(1056*r.length : Nat)
    let old := compute f i
    y (k+4)=g.testBit old.val ∧ y (k+36)=h.testBit old.val := by
  have a := reads (f++[gates g h]) r i z
  have b : compute (f++[gates g h]) i=gates g h (compute f i) := by
    clear a
    induction f generalizing i with
    | nil => rfl
    | cons u f ih => rw [List.cons_append,compute,compute];exact ih _
  rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,b,
    (pair_of_gates _ _ _).1,(pair_of_gates _ _ _).2] at a
  exact a

theorem timed {α : Type} (δ : α → Map) (accept : State → Bool)
    (i : State) (w : List α) :
    let x := row (select (w.map δ) accept) i 0
    run x (ticks (w.length+1)) 4=accept (runDFA δ i w) := by
  have a := (reads (select (w.map δ) accept) [] i 0).1
  have le : (select (w.map δ) accept).length=w.length+1 := by simp [select]
  rw [List.append_nil,read,trace,le] at a
  exact a

end Rule30.Watched.Control.Motion.Duet.Sync
