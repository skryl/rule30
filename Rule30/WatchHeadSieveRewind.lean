import Rule30.WatchHeadSieveHear
import Rule30.QuickLibrarySteerBack

/-! Two inverse ticks cost at most 31 sites of the 155-periodic
left exterior for every choice of predecessor. The right exterior
is blank. Both bounds are uniform in the number of prior commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
open Watched.Control (push pairs shove)
open Quick.Seven.Library.Steer.Back (repair restore)

private abbrev Pair2 := (Bool × Bool) × (Bool × Bool)
private def recover (p : Pair2) : Nat → Pair2
  | 0 => p
  | i+1 =>
    let v := recover p i
    (push (Watched.Control.ground 0 i) v.1,push v.1.1 v.2)

private def actual (x : Row) (j : Int) : Pair2 :=
  ((Rule30.step x j,Rule30.step x (j+1)),x j,x (j+1))

private theorem backOne (x : Row) (j : Int) :
    (x (j-1),x j)=push (Rule30.step x j) (x j,x (j+1)) := by
  simp [push,Rule30.step,localRule]

private theorem recovered {x : Row} {s : Int} (h : Tail (run x 2) s) (i : Nat) :
    actual x (s-↑i)=recover (actual x s) i := by
  induction i with
  | zero => simp [recover]
  | succ i ih =>
    rw [recover,←ih,←h i,show s-↑(i+1:Nat)=s-↑i-1 by omega]
    let j := s-↑i
    change actual x (j-1)=(push (Rule30.step (Rule30.step x) j)
      (Rule30.step x j,Rule30.step x (j+1)),push (Rule30.step x j) (x j,x (j+1)))
    rw [←backOne,←backOne,actual,Int.sub_add_cancel]

private def emptyPair : Pair2 := ((false,false),false,false)

private theorem uniform (p : Pair2) (i : Nat) :
    recover p (i+31)=recover emptyPair (i+31) := by
  induction i with
  | zero =>
    rcases p with ⟨⟨a,b⟩,c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  | succ i ih => rw [Nat.succ_add,recover,ih];rfl

private theorem canonical (i : Nat) :
    recover emptyPair i=(pairs (Watched.Control.ground 0) (false,false) i,
      pairs (shove (Watched.Control.ground 0) false) (false,false) i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [recover,ih];rfl

theorem previous {x : Row} {s : Int} (h : Tail (run x 2) s) : Tail x (s-31) := by
  intro i
  have e := recovered h (i+31)
  rw [uniform,canonical,show s-↑(i+31:Nat)=s-31-↑i by omega] at e
  exact (congrArg (fun v : Pair2 => v.2.1) e).trans
    (Watched.Control.two (y:=Watched.Control.ground 0) (a:=0) (fun _ => rfl) false false i)

theorem earlierWall {x : Row} {s : Int} {k : Nat}
    (h : Tail (run x (2*k)) s) : Tail x (s-31*↑k) := by
  induction k generalizing s with
  | zero => simpa [run] using h
  | succ k ih =>
    rw [Nat.mul_succ,run_add] at h
    rw [show s-31*↑(k+1:Nat)=s-31-31*↑k by omega]
    exact ih (previous h)

def blank : Row := fun _ => false
theorem still (t : Nat) : run blank t=blank := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih];rfl

def past (k : Nat) (b : Bool) := repair blank (16*k) 63 (start [b])

theorem rewound (k : Nat) (b : Bool) :
    run (past k b) (16*k)=start [b] ∧
    ∀ t≤16*k, ∀ i>(63:Int)-16*↑k+↑t, run (past k b) t i=false := by
  have g := Quick.Seven.Library.Steer.Back.restore (x:=blank) (r:=63) (t:=16*k) (y:=start [b]) (by
    intro i l
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i=46+↑j := ⟨(i-46).toNat,by omega⟩
    rw [still,top]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show roof [b]<2^18 by cases b <;> decide +kernel)
      (Nat.pow_le_pow_right (by decide) (by omega))))
  refine ⟨g.1,?_⟩
  intro t h i l
  rw [past,g.2 t h i (by omega),still]
  rfl

theorem lower (k : Nat) (b : Bool) : Tail (past k b) (-248*↑k) := by
  have e : Tail (run (past k b) (2*(8*k))) 0 := by
    rw [show 2*(8*k)=16*k by omega,(rewound k b).1]
    exact wall _
  rw [show -248*↑k=(0:Int)-31*↑(8*k:Nat) by omega]
  exact earlierWall e

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
