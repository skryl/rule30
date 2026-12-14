import Rule30.TransitRippleAccess

/-!
A launch that reaches level i is followed by its next visit after
exactly 8·2^i commands. At that next visit a fixed literal cell
gives the new operand. The same window and the same address are
used indefinitely. Every high level is actually reached.
-/
namespace Rule30.Transit.Ripple
open Ruler (frame)
open HeadContact (Train probe)

def period (i : Nat) := 8*2^i

def test (x : Row) (i : Nat) := probe x 15 ((observe x).rail.distance i)
def raw (x : Row) (i : Nat) :=
  let e := (observe x).rail
  frame x (e.spacing i*Level.lag e i) (e.ray (i+1))

theorem State.iter_add (s : State) (n k : Nat) : s.iter (n+k)=(s.iter n).iter k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,iter,ih,iter]

namespace State
variable (s : State) (i : Nat)

theorem first (m : Nat) :
    s.iter (s.q.wait+8*m)=⟨s.q.root,s.y+m⟩ := by
  have a : (s.iter s.q.wait).q=s.q.root := s.low _
  have b : (s.iter s.q.wait).y=s.y := by
    have c := s.elapsed s.q.wait
    have f := s.q.root.carry.mp s.q.live
    have d : s.q.phase+s.q.wait=8 := by
      have le : s.q.wait≤7 := (Odometer.first_spec ..).1
      unfold Low.phase
      omega
    rw [offset,offset,a,f] at c
    omega
  rw [iter_add,cycle,a,b]

/-- For every solution of the divisibility condition in the future,
the same row supplies a visit with that upper count. -/
theorem occurrence (k : Nat) (future : s.y+1≤2^i*k) :
    let n := s.q.wait+8*(2^i*k-(s.y+1))
    visit (frame s.encode (128*n)) i=true ∧ (s.iter n).y+1=2^i*k := by
  dsimp only
  rw [s.forever,visited,first]
  exact ⟨⟨s.q.live,⟨k,by simp only;omega⟩⟩,by simp only;omega⟩

theorem spacing (v : visit s.encode i=true) :
    visit (s.iter (period i)).encode i=true ∧
      ∀ n, 0<n → n<period i → visit (s.iter n).encode i=false := by
  obtain ⟨on,d⟩ := (s.visited i).mp v
  constructor
  · rw [period,cycle,visited]
    exact ⟨on,by simp only;rw [show s.y+2^i+1=s.y+1+2^i by omega]
                 exact Nat.dvd_add d (Nat.dvd_refl _)⟩
  intro n pos bound
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨a,b⟩ := ((s.iter n).visited i).mp h
  rw [low] at a
  obtain ⟨m,rfl⟩ := (s.q.pulse _ on).mp a
  rw [cycle] at b
  change 2^i∣s.y+m+1 at b
  rw [show s.y+m+1=s.y+1+m by omega] at b
  have p : 2^i∣m := (Nat.dvd_add_iff_right d).mpr b
  have := Nat.le_of_dvd (by omega : 0<m) p
  unfold period at bound
  omega

/-- Both literal outputs are used at the following visit. The new
source bit also selects the conditional write of the second bit. -/
theorem reuse (v : visit s.encode i=true) :
    let z := frame s.encode (128*period i)
    visit z i=true ∧
    test z i=written s.encode i ∧
    raw z i=(raw s.encode i ^^ written s.encode i) := by
  obtain ⟨k,_,d,e⟩ := s.access i v
  have a := ((s.visited i).mp v).1
  have next : (s.iter (period i)).encode=Level.launch s.q.rail i (k+1) := by
    rw [period,cycle,aligned (State.mk s.q (s.y+2^i)) a]
    change s.q.rail.install (s.y+2^i)=_
    rw [Train.install,Level.launch,Nat.mul_succ,← d,show s.y+2^i+1=s.y+1+2^i by omega]
  dsimp only
  rw [s.forever]
  refine ⟨(s.spacing i v).1,?_⟩
  have obs : observe (s.iter (period i)).encode=s.q := by
    rw [(s.iter (period i)).ready.observe,period,cycle]
  simp only [test,written,raw,s.ready.observe,obs]
  rw [next,e]
  refine ⟨(Level.written s.q.rail i k).2.2,?_⟩
  have u := Level.update s.q.rail i k
  rw [Level.target.cell,Level.target.cell] at u
  exact u

end State
end Rule30.Transit.Ripple
