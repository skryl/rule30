import Rule30.ForwardLoomRigidityResult

/-! Even a finite interval of exact transmission gives a quantitative
restriction on all taps at and above the carrier rays. -/
namespace Rule30.ForwardLoom.Rigidity.Family
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

variable (s : Family) {x : Row} {j : Int} {d start stop : Nat}

theorem along (h : Window x j s.lane d start stop) (m : Nat) (l : 31*m≤stop) :
    ∃ (f : Family) (e : Nat), f.lane.k=s.lane.k ∧
      Window x (j+↑m) f.lane e (start+10*m) (stop-31*m) := by
  induction m with
  | zero => exact ⟨s,d,rfl,by simpa using h⟩
  | succ m ih =>
    obtain ⟨f,e,r,b⟩ := ih (by omega)
    have a : f.lag≤10 := by cases f <;> decide
    have c : f.look≤31 := by cases f <;> decide
    rw [show j+↑(m+1:Nat)=j+↑m+1 by omega]
    refine ⟨f.next,e+f.shift,f.period.trans r,?_⟩
    intro t ht vt
    exact f.advance b t (by omega) (by omega)

private theorem matchAt (u v : Fin s.lane.k) :
    ¬∀ i : Fin 14, s.lane.a.testBit ((u.val+i.val)%s.lane.k)≠
      s.lane.a.testBit ((u.val+i.val+v.val)%s.lane.k) := by
  revert v u
  cases s <;> decide +kernel

theorem bound (h : Window x j s.lane d start stop) {n m : Nat}
    (r : Rightmost (frame x n) x (j+↑m-2)) :
    stop<start+n+13+41*m := by
  apply Nat.lt_of_not_ge
  intro g
  obtain ⟨f,e,_,z⟩ := s.along h m (by omega)
  let t := start+10*m
  apply f.matchAt ⟨(e+t)%f.lane.k,Nat.mod_lt _ f.positive⟩
    ⟨n%f.lane.k,Nat.mod_lt _ f.positive⟩
  intro p a
  dsimp only at a
  rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc ((e+t)%f.lane.k),Nat.mod_add_mod] at a
  have b := (z (t+p.val) (by unfold t;omega) (by unfold t;omega)).1
  have c := (z (t+p.val+n) (by unfold t;omega) (by unfold t;omega)).1
  apply (Ruler.front r (t+p.val)).1
  rw [←Ruler.add,Nat.add_comm n,c,b]
  simpa only [Nat.add_assoc] using a.symm

theorem finite {q : Clock} (h : Window q.x j s.lane d start stop)
    (k : Nat) (v : j-2≤q.tap k) :
    stop<start+q.P*2^k+13+41*(q.tap k+2-j).toNat := by
  apply s.bound h
  rw [show j+↑(q.tap k+2-j).toNat-2=q.tap k by omega]
  exact q.change k

end Rule30.ForwardLoom.Rigidity.Family
