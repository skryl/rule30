import Rule30.CompassProbeTape

/-!
All samples below use physical Rule 30 cells. Their launch sites are
separated by 32 and a scan can continue past other launches.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe
open Ruler

def peek (x : Row) (n d : Nat) :=
  run x (32*n+wait d) (↑(32*n:Nat)-14-wait d-d%20)

def raw (x : Row) (n d t : Nat) := run x (32*n+t) (loc d+↑(32*n+t:Nat))

def start (x : Row) (n d : Nat) := raw x n d 0

def pick (x : Row) (n d : Nat) :=
  d+route (mode (loc d)) (raw x n d (wait d)) (raw x n (d+1) (wait d))
    (raw x n (d+2) (wait d))

def written (x : Row) (n d s : Nat) := raw x n s (wait d+5)

def Contact (x : Row) (n d : Nat) :=
  (∀ k<d, peek x n k=label k) ∧ peek x n d=(!label d)

structure Pass (x : Row) (n d s : Nat) : Prop where
  contact : Contact x n d
  select : pick x n d=s
  near : d+2≤s ∧ s≤d+4
  read : ∀ k, d≤k → k≤s → raw x n k (wait d)=start x n k
  keep : ∀ k, d≤k → k<s → raw x n k (wait d+5)=start x n k
  write : written x n d s=(!start x n s)
  reuse : raw x n s (wait d+10)=start x n s

theorem peek.window (x : Row) (n d : Nat) : peek x n d=Probe.window (launch x n) d := by
  rw [peek,Probe.window,launch.view]
  congr 1
  unfold loc wait
  omega

theorem raw.view (x : Row) (n d t : Nat) : raw x n d t=frame (launch x n) t (loc d) :=
  (launch.view x n t _).symm

theorem initial (x : Row) (n d : Nat) : start x n d=launch x n (loc d) := by
  rw [start,raw.view,origin]

theorem pick.at (x : Row) (n d : Nat) :
    pick x n d=d+offset (frame (launch x n) (wait d)) (loc d) := by
  rw [pick,raw.view,raw.view,raw.view,loc.add,loc.add]
  rfl

variable {x y : Row} {n d s : Nat}

theorem Contact.unique (a : Contact x n d) (b : Contact x n s) : d=s := by
  by_cases lt : d<s
  · have e := b.1 d lt
    rw [a.2] at e
    cases h : label d <;> simp [h] at e
  by_cases gt : s<d
  · have e := a.1 s gt
    rw [b.2] at e
    cases h : label s <;> simp [h] at e
  omega

theorem Lead.pass (h : Lead (launch x n) d) :
    Pass x n d (target (launch x n) d) := by
  obtain ⟨a,b,c,e,f⟩ := h.execute
  have r : Gate (frame (launch x n) (wait d)) (loc d) := (h.local (d/20) (by omega)).1
  refine ⟨?_,?_,target.bounds _ _,?_,?_,?_,?_⟩
  · simp only [Contact,peek.window]
    exact h.contact
  · rw [pick.at,a,target]
  · intro k lo hi
    unfold target at hi
    rw [raw.view,initial,show k=d+(k-d) by omega,loc.add,b _ (by omega)]
  · intro k lo hi
    unfold target at hi
    have g := r.write (k-d) (by change k-d≤offset _ _;rw [a];omega)
    rw [raw.view,initial,add,show k=d+(k-d) by omega,loc.add,g,a,b _ (by omega),
      decide_eq_false (by omega),Bool.xor_false]
  · rw [written,raw.view,initial];exact e
  rw [raw.view,initial];exact f

theorem passage (i m : Nat) :
    ∃ s, Pass seed (2^i*(2*m+1)) (clock.tap i) s :=
  ⟨_,(nearest i m).pass⟩

theorem ongoing (n : Nat) (h : 0<n) : ∃ d s, Pass seed n d s := by
  obtain ⟨i,e,_⟩ := every n h
  exact ⟨_,_,e.pass⟩

theorem quiet (d : Nat) : peek seed 0 d=label d := by
  rw [peek.window,window,launch,Nat.mul_zero,origin,wait,
    seed.clear _ (by unfold loc;omega),label,rail,rail,
    show (loc d+3*↑(10*(d/20):Nat))%5=loc d%5 by omega]

theorem distant (k : Nat) : ∃ n d s, Pass seed n d s ∧ k≤d ∧ k≤wait d := by
  obtain ⟨n,d,h,a,b⟩ := unlimited k
  exact ⟨n,d,_,h.pass,a,b⟩

end Rule30.Rotor.Front.Pair.Compass.Probe
