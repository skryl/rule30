import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareAgeRead
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareFeedback

/-! When the eastern part has returned, the leading difference of
the two *whole* words is the difference seen by the detector. This
holds on every multiple of one fixed sampling interval. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age

def aligned (s : Source) (n : Nat) :=
  agrees (word s 0) (word s n) (-2)

def rank (s : Source) (n j : Nat) :=
  Loop.lead (word s 0) (word s n) (-3-↑j)

theorem eastReturn (s : Source) (k m : Nat) :
    agrees (word s m) (word s (m+2^k)) (55-↑k) := by
  have g : ∀i,54<i → s.base i=false := by
    rw [←start]
    exact blank s 0
  intro i h
  have f := Cascade.prefix_period (s.base) 54 g k m (54-i) (by omega)
  rw [Cascade.frame,Cascade.frame,
    show (54:Int)+↑(m+2^k:Nat)-(54-i)=↑(m+2^k:Nat)+i by omega,
    show (54:Int)+↑m-(54-i)=↑m+i by omega] at f
  exact f.symm

theorem grid (s : Source) (k : Nat) (l : 57≤k) (m : Nat) :
    aligned s (2^k*m) := by
  induction m with
  | zero => rw [Nat.mul_zero];exact fun _ _ => rfl
  | succ m ih =>
    rw [Nat.mul_succ]
    exact fun i h => (ih i h).trans (eastReturn s k (2^k*m) i (by omega))

theorem whole {s : Source} {n j : Nat} (a : aligned s n) (d : depth s n j) :
    rank s n j := by
  have g : ∀x : Row,∀k : Nat,read x 0 k=x (-3-↑k) := fun x k => by
    rw [read,Marker.slice,Rule30.run,Int.natCast_zero,Int.sub_zero]
  have r := d.1
  rw [g,g] at r
  refine ⟨r,?_⟩
  intro i h
  by_cases b : -2≤i
  · exact a i b
  have k := d.2 (-3-i).toNat (by omega)
  rw [g,g,show (-3:Int)-↑(-3-i).toNat=i by omega] at k
  exact k

theorem localDepth {s : Source} {n j : Nat} (r : rank s n j) :
    depth s n j := by
  unfold depth differs
  simp only [read,Marker.slice,Rule30.run,Int.natCast_zero,Int.sub_zero]
  exact ⟨r.1,fun k h => r.2 _ (by omega)⟩

theorem later {s : Source} {n j : Nat} (r : rank s n j) (m : Nat) :
    Loop.lead (word s m) (word s (n+m)) (-3-↑j) := by
  have h := Loop.carry r m
  have g := increment s 0 m
  rw [Nat.zero_add] at g
  rw [←g,←increment s n m]
  constructor
  · rw [Loop.frame,Loop.frame,Int.add_comm]
    exact h.1
  intro i hi
  exact h.2 _ (by omega)

theorem delayed (s : Source) (b : Nat) :
    ∃n,0<n ∧ aligned s n ∧ ∃t,b<t ∧ first (word s n) t := by
  let k := 60+2*b
  have a := grid s k (by unfold k;omega) 1
  rw [Nat.mul_one] at a
  have p : 0<(2:Nat)^k := Nat.pow_pos (by decide)
  obtain ⟨j,_,f⟩ := locate s p
  have l : 2*b+2≤j := by
    apply Classical.byContradiction
    intro h
    have g := eastReturn s k 0
    rw [Nat.zero_add] at g
    exact (whole a f).1 (g _ (by unfold k;omega))
  exact ⟨2^k,p,a,j/2,by omega,arrival f⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age
