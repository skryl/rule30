import Rule30.ForwardLoomRigidityFamily

/-! No rightmost difference with a time translate can lie on or
above these two carrier rays. The result needs neither a prescribed
upper suffix nor a periodicity assumption on that suffix. -/
namespace Rule30.ForwardLoom.Rigidity
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

private theorem phaseAt (n d k p : Nat) (h : p<k) :
    ∃t≥n, (d+t)%k=p := by
  have z := Nat.mod_lt (d+n) (by omega : 0<k)
  refine ⟨n+(k-(d+n)%k)+p,by omega,?_⟩
  rw [show d+(n+(k-(d+n)%k)+p)=p+k*((d+n)/k+1) by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div (d+n) k
    omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

namespace Family

variable (s : Family) {x : Row} {j : Int} {d start : Nat}

theorem matchLater (h : Align x j s.lane d start)
    (i : Int) (l : j-2≤i) (n : Nat) :
    ∃t≥start,frame x t i=frame x (t+n) i := by
  obtain ⟨f,e,u,_,_,g⟩ := s.spread h i l
  apply Classical.byContradiction
  intro neg
  apply f.overlap ⟨n%f.lane.k,Nat.mod_lt _ f.positive⟩
  intro p eq
  obtain ⟨t,b,a⟩ := phaseAt (u+start) e f.lane.k p.val p.isLt
  apply neg
  refine ⟨t,by omega,?_⟩
  have r := (g t (by omega)).1
  have z := (g (t+n) (by omega)).1
  rw [show i+2-2=i by omega] at r z
  rw [r,z,a,←Nat.add_assoc,←Nat.mod_add_mod,←Nat.add_mod_mod,a]
  exact eq

theorem limit (h : Align x j s.lane d start)
    {i : Int} {n : Nat} (v : Rightmost (frame x n) x i) : i<j-2 := by
  apply Int.lt_of_not_ge
  intro l
  obtain ⟨t,_,g⟩ := s.matchLater h i l n
  apply (Ruler.front v t).1
  rw [←Ruler.add,Nat.add_comm n t,g]

theorem noTap {q : Clock} (h : Align q.x j s.lane d start) (k : Nat) :
    q.tap k<j-2 := s.limit h (q.change k)

private theorem longPeriod (q : Clock) (i : Int) (k : Nat) (h : q.tap k<i)
    (u t : Nat) : frame q.x (t+q.P*(2^k*u)) i=frame q.x t i := by
  have a (p : Int) (l : i≤p) : frame q.x (q.P*(2^k*u)) p=q.x p := by
    have z := q.periodic 0 k u p (by omega)
    rw [Nat.zero_add,q.zero] at z
    exact z
  rw [Nat.add_comm,Ruler.add]
  exact Ruler.same a _ _ (Int.le_refl _)

theorem permanent {q : Clock} (h : Align q.x j s.lane d start) (i : Int) (l : j-2≤i) :
    ∃ (f : Family) (e : Nat), f.lane.k=s.lane.k ∧
      ∀t,frame q.x t i=f.lane.a.testBit ((e+t)%f.lane.k) := by
  obtain ⟨f,e,u,eq,_,g⟩ := s.spread h i l
  have a : q.tap 0<i := by have := s.noTap h 0;omega
  refine ⟨f,e,eq,?_⟩
  intro t
  have p : 0<q.P*f.lane.k := Nat.mul_pos q.positive f.positive
  have b : u≤t+q.P*(2^0*(f.lane.k*u)) := by
    rw [Nat.pow_zero,Nat.one_mul,←Nat.mul_assoc]
    have := Nat.mul_le_mul_right u p
    omega
  have k := (g _ b).1
  rw [show i+2-2=i by omega,longPeriod q i 0 a,Nat.pow_zero,Nat.one_mul,
    show e+(t+q.P*(f.lane.k*u))=e+t+f.lane.k*(q.P*u) by ac_rfl,
    Nat.add_mul_mod_self_left] at k
  exact k

end Family
end Rule30.ForwardLoom.Rigidity
