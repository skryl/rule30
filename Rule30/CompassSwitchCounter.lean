import Rule30.CompassSwitchLogic

/-!
Every signed walk is executed for all time by a single initial row.
Each reversal decision is computed, stored and read again. Zero is
reported at a fixed position even if the walk has changed direction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Switch
open Ruler

def Port.undo (v : Port) : Port :=
  ⟨!v.c,v.h ^^ !v.c,v.b ^^ v.h,v.d ^^ ((v.b ^^ v.h)==(!v.c))⟩

theorem Port.cancel (u : Port) : u.advance.undo=u := by
  obtain ⟨c,h,b,d⟩ := u
  exact (show ∀ c h b d : Bool, let u : Port := ⟨c,h,b,d⟩
    u.advance.undo=u by decide +kernel) c h b d

theorem page.port (u : Bool) (z : Int) : raw (page u z)=(locate u z).port := by
  have base : raw (page u 0)=(locate u 0).port := by
    rw [page.zero,seed.raw]
    cases u <;> decide
  have step (k : Int) : raw (page u (k+1))=(locate u (k+1)).port ↔
      raw (page u k)=(locate u k).port := by
    rw [page.next,← locate.next,State.port_next]
    refine ⟨fun h => ?_,congrArg Port.advance⟩
    simpa only [Port.cancel] using congrArg Port.undo h
  obtain ⟨n,rfl|rfl⟩ : ∃ n : Nat, z=↑n ∨ z= -↑n := ⟨_,Int.natAbs_eq z⟩
  · induction n with
    | zero => exact base
    | succ n ih => rw [show (↑(n+1:Nat):Int)=↑n+1 by omega,step];exact ih
  induction n with
  | zero => rw [Int.natCast_zero,Int.neg_zero];exact base
  | succ n ih =>
    apply (step _).mp
    rw [show -(↑(n+1:Nat):Int)+1= -↑n by omega]
    exact ih

def install (s : State) := world (trend s) (rank s)
def position (s : State) := 64*rank s
def sample (x : Row) (j : Int) := raw (fun i => x (j+i))

theorem sample.at (s : State) (t : Nat) :
    sample (run (install s) t) (position s+t)=raw (frame (page (trend s) (rank s)) t) := by
  rw [sample]
  apply congrArg raw
  funext i
  rw [position,install,world.at,show 64*rank s+↑t+i-64*rank s-↑t=i by omega]

theorem read (s : State) : sample (install s) (position s)=s.port := by
  have a := sample.at s 0
  rw [run,Int.natCast_zero,Int.add_zero,origin,page.port,locate.exact] at a
  exact a

theorem forever (s : State) (n : Nat) :
    run (install s) (64*n)=install (iterateSource next s n) := by
  rw [trajectory,install,install,world.after,locate.rank,locate.trend]

theorem live (s : State) (n : Nat) :
    sample (run (install s) (64*n)) (position s+↑(64*n:Nat))=
      (iterateSource next s n).port := by
  rw [sample.at,page.after,page.port,trajectory]

/-- The full sequence of 50-tick decisions and 14-tick executions is
on the same orbit as the unbounded counter. -/
theorem operation (s : State) (n : Nat) :
    let peek := fun t : Nat => sample (run (install s) t) (position s+t)
    let t := 64*n
    let u := peek t
    let q := peek (t+50)
    let v := peek (t+64)
    u=(iterateSource next s n).port ∧
    q=u.prepare ∧ v=q.apply ∧ v.b=(u.b ^^ q.h) ∧
    v.low=(u.low+if u.b then 1 else 3)%4 := by
  refine ⟨live s n,?_⟩
  simp only [sample.at]
  exact feedback (page.armed (trend s) (rank s)) n

theorem reverses (s : State) (n : Nat) :
    let dir := fun i : Nat =>
      (sample (run (install s) (64*i)) (position s+↑(64*i:Nat))).b
    ∃ i : Nat, n≤i ∧ i<n+4 ∧ dir (i+1)≠dir i := by
  obtain ⟨i,a,b⟩ := reversal (iterateSource next s n)
  refine ⟨n+i,by omega,by omega,?_⟩
  simp only [live,trajectory,locate.rank,locate.trend] at b ⊢
  rw [show rank s+↑(n+i+1:Nat)=rank s+↑n+↑(i+1:Nat) by omega,
    show rank s+↑(n+i:Nat)=rank s+↑n+↑i by omega]
  exact b

theorem signal (s : State) (t : Nat) :
    alarm.fires (run (install s) t) ↔ position s+t=0 ∨ position s+t=128 :=
  alarm.exact ..

theorem zero (s : State) (n : Nat) :
    alarm.fires (run (install s) (64*n)) ↔ (iterateSource next s n).y=0 := by
  change _ ↔ stop _
  rw [signal,stop.iff,trajectory,locate.rank,position]
  omega

def sim : Simulation next stop alarm where
  Rel s x := x=install s
  finish := by
    rintro s x rfl h
    rw [install,alarm.reaches]
    have a := (stop.iff s).mp h
    omega
  advance := by
    rintro s x rfl h
    refine ⟨64,by decide,?_,?_⟩
    · rw [install,install,rank.next,trend.next,show 64=64*1 by decide,world.after]
      rfl
    intro t ht u
    have p := (signal _ _).mp u
    apply h
    rw [stop.iff]
    unfold position at p
    omega

theorem exact_halt (s : State) : Halts next stop s ↔ alarm.eventually (install s) :=
  sim.correct (show sim.Rel s (install s) from rfl)

theorem outcome (s : State) : alarm.eventually (install s) ↔ rank s≤2 :=
  alarm.reaches ..

end Rule30.Rotor.Front.Pair.Compass.Switch
