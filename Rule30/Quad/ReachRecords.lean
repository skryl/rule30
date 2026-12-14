import Rule30.Quad.ReachRay
import Rule30.Quad.RemoteStore

/-!
Fix any round boundary and the physical records of the earlier answers.
Each record has a path of active comparisons back to every sufficiently
late sample. The outward parts run along straight rightward rays with
at most three vertical tests. The inward path never moves right.
-/
namespace Rule30.Quad.Reach
open Station (Ready)
open Compact (processor)
open Remote (tick State)
open Remote.Store (site)

variable {x : Row} {r a b k : Int} {old : Bool} {s t u n m i w : Nat}

theorem meet (p : Path x s a t b) (start : k+↑s≤a) (stop : b≤k+↑t) :
    ∃ u≥s, ∃ n : Nat, n≤3 ∧ Path x u (k+↑u-↑n) t b := by
  induction p with
  | start =>
    exact ⟨s,Nat.le_refl _,0,by decide,by rw [show k+↑s-↑(0:Nat)=a by omega];exact .start⟩
  | @push v c m d p l ih =>
    by_cases e : c≤k+↑v
    · obtain ⟨u,hu,n,hn,q⟩ := ih e
      exact ⟨u,hu,n,hn,.push q l⟩
    refine ⟨m,by have := l.before;have := p.bounds;omega,(k+↑m-d).toNat,?_,?_⟩
    · have := l.position
      have := l.duration
      omega
    rw [show k+↑m-↑(k+↑m-d).toNat=d by omega]
    exact .start

def turn (r k : Int) (s : Nat) := s+3*width r k
def deadline (r k : Int) (s : Nat) := turn r k s+cost (k+↑(turn r k s)+1).toNat

structure Route (x : Row) (s : Nat) (a : Int) (t : Nat) : Prop where
  via : ∃ u≥s, ∃ n : Nat, n≤3 ∧
    Outward x s a n u (a-↑s+↑u-↑n) ∧ Path x u (a-↑s+↑u-↑n) t 1

theorem fixed_destination (h : Ready x processor old) (f : Top x r)
    (behind : k+1<r) (pos : 1≤k+↑s) (late : deadline r k s≤t) :
    Route x s (k+↑s) t := by
  let v := turn r k s
  have enough : v+cost (k+↑v+1).toNat≤t := late
  obtain ⟨u,hu,p⟩ := to_site_one h v (k+↑v+1).toNat enough
  obtain ⟨y,hy,uy,j,hj,q⟩ := retreat x hu (1+↑(k+↑v+1).toNat)
  have normal : s≤v := by unfold v turn;omega
  obtain ⟨z,hz,n,hn,w⟩ := meet (k:=k) (q.thenPath p) (by omega) (by omega)
  constructor
  refine ⟨z,by omega,n,hn,?_⟩
  rw [show k+↑s-↑s+↑z-↑n=k+↑z-↑n by omega]
  refine ⟨spread f behind n hn ?_,w⟩
  have e := Nat.mul_le_mul_right (width r k) hn
  unfold v turn at hy
  omega

theorem top (h : State x w) : ∃ r : Int, 0≤r ∧ r≤1+↑w.log2 ∧ Top x r := by
  obtain ⟨b,q⟩ := h.ready
  have one : x 0=true := q.left.head.trans (Station.head processor)
  have ne : x≠empty := by
    intro e
    rw [e] at one
    contradiction
  have high (i : Int) (hi : 1+↑w.log2<i) : x i=empty i := by
    rw [show i=1+↑(i-1).toNat by omega,←h.word]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (show 0<2 by decide) (by omega)))
  obtain ⟨r,f⟩ := exists_rightmost ne high
  refine ⟨r,?_,?_,f⟩
  · apply Classical.byContradiction
    intro negative
    have z := f.2 0 (by omega)
    rw [one] at z
    contradiction
  apply Classical.byContradiction
  intro large
  exact f.1 (high _ (by omega))

def recorded (x : Row) (m i : Nat) :=
  Rightmost (run (flip (run x (tick i)) 1) (m*272-tick i)) (run x (m*272)) (site m i)

theorem outward (x : Row) (prior : i<m) : recorded x m i :=
  straight x (tick i) 1 (by unfold tick;omega)

structure Connection (x : Row) (m i n : Nat) : Prop where
  direct : recorded x m i
  back : Route x (m*272) (site m i) (tick n)
  phase : Compact.Phase (run x (tick n))
  reports : Compact.alarm.fires (run x (tick n)) ↔ run x (tick n) 1=true

theorem return_path (h : State x w) (prior : i<m) :
    ∃ d, ∀ n≥d, Connection x m i n := by
  obtain ⟨r,lo,_,f⟩ := top h
  obtain ⟨old,v⟩ := h.ready
  let k : Int := 1-↑(tick i)
  let d := deadline r k (m*272)
  refine ⟨d,?_⟩
  intro n hn
  have p := (Compact.phase_iff v (tick n)).mpr ⟨n,rfl⟩
  refine ⟨outward _ prior,?_,p,by rw [Compact.fires,and_iff_right p]⟩
  rw [show site m i=k+↑(m*272) by unfold site k;omega]
  refine fixed_destination v f ?_ ?_ ?_
  · unfold k tick
    omega
  · unfold k tick
    omega
  change d≤tick n
  unfold tick
  omega

/-- Choose one observation row, then one common sample to receive a
path from each of its earlier records. Later samples work as well. -/
theorem archive (h : State x w) (m : Nat) :
    ∃ d, ∀ n≥d, ∀ i<m, Connection x m i n := by
  have aux (l : Nat) (hl : l≤m) : ∃ d, ∀ n≥d, ∀ i<l, Connection x m i n := by
    induction l with
    | zero => exact ⟨0,fun _ _ _ he => by omega⟩
    | succ l ih =>
      obtain ⟨d,q⟩ := ih (by omega)
      obtain ⟨e,p⟩ := return_path h (show l<m by omega)
      refine ⟨max d e,?_⟩
      intro n hn i hi
      by_cases a : i=l
      · subst i;exact p n (by omega)
      exact q n (by omega) i (by omega)
  exact aux m (Nat.le_refl _)

theorem distant (h : State x w) (i s : Nat) (a : Int) :
    ∃ m, i<m ∧ s<m*272 ∧ a<site m i ∧ ∃ d, ∀ n≥d, Connection x m i n := by
  let m := i+s+a.toNat+1
  have e : i<m := by unfold m;omega
  exact ⟨m,e,by unfold m;omega,by unfold site m tick;omega,return_path h e⟩

end Rule30.Quad.Reach
