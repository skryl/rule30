import Rule30.CompassQueueFlareRunwayLiveClock

/-! On input 10 the unmarked command appends another 10
on every visit to slot zero. The same raw clock realizes every
move, with strictly increasing physical dates. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live
open CTS (next halted)
open Focus.Path (state elapsed live)

def current (s : Tape) := state program (tape s)
def stamp (s : Tape) (i : Nat) := 2*elapsed program (tape s) i

theorem cycle (k : Nat) :
    current branch (2*k)=current branch 0 ∧
    current branch (2*k+1)=current branch 1 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have e : current branch (2*(k+1))=current branch 0 := by
      rw [show 2*(k+1)=2*k+1+1 by omega,current,Focus.Path.successor]
      change next (current branch (2*k+1))=_
      rw [ih.2]
      rfl
    refine ⟨e,?_⟩
    rw [current,Focus.Path.successor]
    change next (current branch (2*(k+1)))=_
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

theorem repeatMoves (s : Tape) {i : Nat} (h : live program (tape s) (i+1)) :
    let q := clock s
    let u := elapsed program (tape s) i
    let v := elapsed program (tape s) (i+1)
    q.parse (q.row u) (3*i) (current s i).tape=true ∧
      (∀ t,q.RawMove [2,0] (q.row u) t ↔ t=v-u) ∧
      stamp s (i+1)=stamp s i+q.P*(v-u) ∧ 0<v-u := by
  obtain ⟨_,p,t,l,r,g,_⟩ := Focus.Path.move (loaded s) rfl h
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
    q.parse (q.row u) (3*(2*k)) [true,false]=true ∧
    q.parse (q.row v) (3*(2*k+1)) [false,true,false]=true ∧
    q.parse (q.row w) (3*(2*k+2)) [true,false]=true ∧
    (∀ t,q.RawMove [2,0] (q.row u) t ↔ t=v-u) ∧
    (∀ t,q.RawMove [2,0] (q.row v) t ↔ t=w-v) ∧ 0<v-u ∧ 0<w-v := by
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
  Nat.mul_lt_mul_of_pos_left (Focus.Path.earlier (loaded branch) rfl
    (fun k _ => (alive k).1) h) (by decide)

theorem unbounded (t : Nat) : ∃ k,t<stamp branch (2*k) := by
  have h (i : Nat) : i≤stamp branch i := by
    induction i with
    | zero => omega
    | succ i ih => have z := later i (i+1) (by omega);omega
  exact ⟨t+1,Nat.lt_of_lt_of_le (by omega) (h _)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live
