import Rule30.CyclicScanShuttleReturn

/-! The first displayed block is already an operand. Exchanging that
whole word, or changing its first cell alone, gives the opposite payload
on the first visit of the next pass. Every intervening head and append
remains unchanged, for an arbitrary initial mask. -/
namespace Rule30.CyclicScan.Shuttle.Queue
open ForwardLoom.Braid
open Twin (Bits Update)
open Routing.Op (LeftEq)
open CTS
set_option Elab.async false

variable {x y : Row} {v : List Bool} {z : Bits} {n : Nat} {a : Bool}

def rewrite (x : Row) (full : Bool) := Dual.editAt (run x 164) (-73) full
def resumed (x : Row) (full : Bool) := run (rewrite x full) 12901

theorem durations (v : List Bool) (n j : Nat) : clock (feed v) n j=tick j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [clock,ih,tick,tick,Nat.mul_succ]
    rfl

theorem same (h : Live x (feed v) n z) (g : Live y (feed v) n z) (j : Nat) :
    seen x j=seen y j ∧ sent x j=sent y j := by
  let f := use v ((n+j)%span v)
  let w := state (feed v) n z j
  let tail := stock (feed v) (n+j+1)
  have bx : Twin.Station (visit x j) (Dual.plate f tail) w := by
    have u := (h.advance j).prepared
    rw [durations] at u
    exact u
  have by' : Twin.Station (visit y j) (Dual.plate f tail) w := by
    have u := (g.advance j).prepared
    rw [durations] at u
    exact u
  rw [seen,seen,sent,sent,run_add x (tick j) 148,run_add y (tick j) 148,
    run_add x (tick j) 164,run_add y (tick j) 164]
  exact ⟨(firstRead bx).trans (firstRead by').symm,(lastWrite bx).trans (lastWrite by').symm⟩

theorem changed (h : Ready x v n (false,a)) (full : Bool) :
    Live (resumed x full) (feed v) (span v*n+1) (a,false) := by
  have q := (h.reaches (show 0≤span v by omega)).now (by unfold span;omega)
  have u := Dual.assign q (by rfl) full
  change Twin.Station (resumed x full) (stock (feed v) (span v*n+1)) (!(!a),false) at u
  rwa [Bool.not_not] at u

theorem exposed (h : Ready x v n (false,a)) :
    let u := run x 164
    u (-73)=(!a) ∧ u (-72)=true ∧ u (-71)=a ∧
    rewrite x false=ForwardLoom.Braid.edit u (-73) a ∧
    emit (rewrite x true)=block a := by
  have q := ((h.reaches (show 0≤span v by omega)).now (by unfold span;omega))
  obtain ⟨b,c,d⟩ := (Dual.outlet q).bits
  change run x 164 (-73)=(!a) at b
  change run x 164 (-72)=true at c
  change run x 164 (-71)=(!(!a)) at d
  rw [Bool.not_not] at d
  refine ⟨b,c,d,?_,?_⟩
  · funext i
    rw [rewrite,Dual.editAt,ForwardLoom.Braid.edit]
    by_cases t : i= -73
    · subst i;simp [b]
    simp [t,Ne.symm t]
  simp [emit,rewrite,Dual.editAt,block,b,c,d]

theorem switched (h : Ready x v 0 (false,a)) (full : Bool) (e : Row) (j : Nat) :
    let w := seed v (false,!a) e
    seen (resumed x full) j=seen w (j+1) ∧ sent (resumed x full) j=sent w (j+1) := by
  have r : Ready (seed v (false,!a) e) v 0 (false,!a) := by
    rw [Ready,Nat.mul_zero]
    exact launch _ _ _
  have g := r.reaches (show 1≤span v by unfold span;omega)
  rw [Round,memory,Bool.not_not] at g
  have p := same (changed h full) g j
  dsimp only
  rw [show j+1=1+j by omega,seenAdd _ 1,sentAdd _ 1]
  exact p

theorem delayed (v : List Bool) (a full : Bool) (e : Row) :
    let x := seed v (false,a) e
    let y := resumed x full
    (∀j,j+1<span v → seen y j=seen x (j+1) ∧ sent y j=sent x (j+1)) ∧
      seen y (span v-1)=block a ∧ seen x (span v)=block (!a) := by
  have h : Ready (seed v (false,a) e) v 0 (false,a) := by
    rw [Ready,Nat.mul_zero]
    exact launch _ _ _
  have g (b : Bool) (j : Nat) (l : j<span v) := heads v (false,b) e 0 l
  have f (b : Bool) := (heads v (false,b) e 1 (show 0<span v by unfold span;omega)).1
  simp only [Nat.mul_zero,Nat.zero_add,turns,Nat.mul_one,Nat.add_zero] at g f
  dsimp only
  constructor
  · intro j l
    obtain ⟨b,c⟩ := switched h full e j
    rw [b,c,(g _ _ l).1,(g _ _ l).1,(g _ _ l).2,(g _ _ l).2,symbol,symbol]
    exact ⟨rfl,rfl⟩
  obtain ⟨b,_⟩ := switched h full e (span v-1)
  rw [show span v-1+1=span v by unfold span;omega] at b
  rw [b,f,f]
  simp [symbol,roll]

end Rule30.CyclicScan.Shuttle.Queue
