import Rule30.LampStopStationPort

/-!
Actual and comparison recordings start from the same input row.
The gate can be tested either at its two encoded inputs or at one
fixed output site. The unedited row uses its freshly generated bit.
-/
namespace Rule30.LampStop.Station
open Quick Quick.Stop Quick.Stop.Free Quick.Stop.Free.Port
open Quick.Stop.Free.Port.Map.Ten (Break marker)
set_option Elab.async false

variable {x y u : Row} {k : Nat}

theorem actual (h : Primed x) (e : eligible x k) (l : 3≤k) :
    Joined x k (run x) (run x (11*k+3)) := by
  refine ⟨(ordinary h e l).1,fun _ _ _ _ => rfl,?_⟩
  intro t ge
  rw [←run_add,Nat.add_sub_of_le ge]

/-- At all eligible trials after three misses, this is the high
that ends the unique site-3 marker. If false the gate is rearmed. -/
theorem physical (h : Primed x) (e : eligible x k) (l : 3≤k) :
    run x (due k) 3=(A x k && C x k) ∧
    (A x k=true → C x k=true → Break (run x) (due k)) ∧
    ((A x k && C x k)=false → Primed (run x (next k)) ∧
      ∀ v<due k+11,run x v 3=idle v) := by
  have r := response h e (actual h e l)
  have g := (ordinary h e l).2.2.2
  unfold G nand at g
  rw [g] at r
  refine ⟨r.1.trans (Bool.not_not _),fun a c => r.2.1 ?_,fun m => r.2.2 ?_⟩
  · rw [a,c];rfl
  rw [m];rfl

def put (y : Row) (b : Bool) : Row := fun i => if i=22 then b else y i

def force (x : Row) (k : Nat) (b : Bool) : Recording :=
  let s := 11*k+3
  fun t => if t<s then run x t else run (put (run x s) b) (t-s)

theorem only (x : Row) (k : Nat) (b : Bool) (i : Int) :
    force x k b (11*k+3) i=(if i=22 then b else run x (11*k+3) i) := by
  unfold force
  rw [if_neg (by omega),Nat.sub_self,run,put]

theorem changed (h : Primed x) (e : eligible x k) (l : 3≤k) (b : Bool) :
    Joined x k (force x k b) (put (run x (11*k+3)) b) := by
  have q := (ordinary h e l).1
  refine ⟨⟨?_,?_⟩,fun t lt _ _ => by unfold force;rw [if_pos lt],
    fun t ge => by unfold force;rw [if_neg (by omega)]⟩
  · intro i hi
    rw [put,if_neg (by omega),q.west i hi]
  intro i hi
  rw [put,if_neg (by omega),q.frame i hi]

/-- A one-cell comparison on every miss (including all the misses
of an infinite run) moves the break to this trial. A one-cell
comparison on the actual low postpones the break by at least one
cycle, and may prevent it entirely. -/
theorem control (h : Primed x) (e : eligible x k) (l : 3≤k) :
    Break (force x k false) (due k) ∧
    Primed (force x k true (next k)) ∧ ∀ v<due k+11,force x k true v 3=idle v :=
  ⟨stop h e (changed h e l false) rfl, resetClock h e (changed h e l true) rfl⟩

/-- A comparison on a low cell within the previous cycle tests
the origin of each new high. Restoring the old bit changes the
physical alarm even on the thousandth trial. -/
theorem restore (h : Primed x) (e : eligible x (k+2)) (l : 3≤k) :
    run x (11*k+6) 22=false ∧ G x (k+1)=true ∧ run x (due (k+1)) 3=false ∧
    Break (force x (k+1) false) (due (k+1)) := by
  have p : eligible x (k+1) := fun j hj => e j (by omega)
  have m := e (k+1) (by omega)
  have q := decision h p (by omega)
  rw [m] at q
  have v := (physical h p (by omega)).1
  rw [←(ordinary h p (by omega)).2.2.1,m] at v
  exact ⟨(rewritten h p l).2.2.2.1,q,v,(control h p (by omega)).1⟩

def pins (x : Row) (k : Nat) (a c : Bool) : Recording :=
  let s := 11*k+2
  fun t => if t<s then run x t else run (install (run x (11*k)) a c) (t-s)

theorem pinPath (h : Primed x) (e : eligible x k) (a c : Bool) :
    Joined x k (pins x k a c) (step (install (run x (11*k)) a c)) := by
  refine ⟨(separate (h.visit e) a c).1,?_,?_⟩
  · intro t lt i hi
    unfold pins
    split
    · rfl
    next b =>
      rw [show t=11*k+2 by omega,Nat.sub_self,run,install,if_neg (by omega),
          if_neg (by omega),if_neg (by omega),run_add]
  intro t ge
  unfold pins
  rw [if_neg (by omega),show t-(11*k+2)=1+(t-(11*k+3)) by omega,run_add]
  rfl

/-- All four settings work from every eligible trial, including
startup. These comparisons replace only the two rails and site 23. -/
theorem independent (h : Primed x) (e : eligible x k) (a c : Bool) :
    pins x k a c (due k) 3=(a && c) ∧
    (a=true → c=true → Break (pins x k a c) (due k)) ∧
    ((a && c)=false → Primed (pins x k a c (next k)) ∧
      ∀ v<due k+11,pins x k a c v 3=idle v) := by
  have r := response h e (pinPath h e a c)
  rw [(separate (h.visit e) a c).2,nand] at r
  refine ⟨r.1.trans (Bool.not_not _),fun u v => r.2.1 ?_,fun m => r.2.2 ?_⟩
  · rw [u,v];rfl
  rw [m];rfl

end Rule30.LampStop.Station
