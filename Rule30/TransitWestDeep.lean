import Rule30.TransitWestPhase

/-!
At any requested depth, some two phases of the same growing register
agree literally on a long initial interval. A common finite receiver
has to wait for data from beyond that interval, then stores the answer
forever. The same construction works for every nonempty finite source.
-/
namespace Rule30.Transit.West
open Ruler (frame)
open Carrier (ray)
open Center (Edge)
open Sense (Level)
open Plan.Packed (pack pack_bit pack_lt)

def Match (x y : Row) (d : Int) (width : Nat) : Prop :=
  ∀ i : Int, 0≤i → i<width → x (d+i)=y (d+i)

variable {x y : Row} {a b d : Int} {n k T : Nat}

theorem Match.quiet (h : Match x y d (2*k)) : Common x y d k := by
  intro t lt
  have hi (i : Int) (u : 0≤i) (v : i≤1) : frame x t (d+i)=frame y t (d+i) := by
    apply light_cone
    intro j l r
    simpa only [show d+(j-d)=j by omega] using h (j-d) (by omega) (by omega)
  have low := hi 0 (by decide) (by decide)
  simp only [Int.add_zero] at low
  rw [trace,trace,pair,pair,low,hi 1 (by decide) (by decide)]

theorem collision (x : Row) (d : Int) (w : Nat) :
    ∃ i j, i<j ∧ j≤2^w ∧ Match (frame x i) (frame x j) d w := by
  let key (i k : Nat) := frame x i (d+k)
  obtain ⟨i,j,lt,le,e⟩ := Cascade.duplicate (2^w) (fun i => pack (key i) w)
    (fun i => pack_lt (key i) w)
  refine ⟨i,j,lt,le,fun u lo hi => ?_⟩
  have eq := congrArg (fun s => Nat.testBit s u.toNat) e
  simpa [key,pack_bit,show u.toNat<w by omega,Int.toNat_of_nonneg lo] using eq

theorem Test.hidden (p : Test x y d T) (h : Match x y d (2*k)) :
    k≤index x y d T ∧ ∀ j : Int, j<start x y d T+2*k →
      judge x y d T x j=judge x y d T y j := by
  refine ⟨Nat.le_of_not_gt (fun lt => p.first.ne (h.quiet _ lt)),fun j hj => ?_⟩
  let a := start x y d T
  by_cases l : j<a
  · exact (p.layout x y).2.1 j l
  change j<a+2*k at hj
  have e := h (j-a) (by omega) (by omega)
  simp only [judge,receiver,load,prepare,attach]
  change (if j<a then _ else x (d+(j-a)))=(if j<a then _ else y (d+(j-a)))
  rw [if_neg l,if_neg l,e]

theorem deep (p : Level x d (2*k)) :
    ∃ i j, i<j ∧ j<2^(2*k+1) ∧
      let u := frame x i
      let v := frame x j
      let T := 2^(2*k+1)
      Match u v d (2*k) ∧ Test u v d T ∧ k≤index u v d T := by
  obtain ⟨i,j,lt,le,m⟩ := collision x d (2*k)
  have hp := Nat.two_pow_pos (2*k)
  have hi : j<2^(2*k+1) := by rw [Nat.pow_succ];omega
  have q := (phases p (Nat.lt_trans lt hi) hi (Nat.ne_of_lt lt)).1
  exact ⟨i,j,lt,hi,m,q,(q.hidden m).1⟩

/-- The right background remains blank through preparation and at every
later tick in the frame moving right. -/
theorem blank (stop : ∀ j>b, x j=false) (t : Nat) (j : Int) (hi : b<j) :
    frame x t j=false := by
  induction t generalizing j with
  | zero => rw [Ruler.origin];exact stop _ hi
  | succ t ih => rw [tick,ih _ hi,ih _ (by omega),ih _ (by omega)];rfl

theorem Test.right_background {z : Row} {i : Nat} (p : Test x y d T)
    (stop : ∀ j>b, z j=false) (t : Nat) (j : Int)
    (lo : start x y d T≤j) (hi : b<d+(j-start x y d T)) :
    frame (judge x y d T (frame z i)) t j=false := by
  let a := start x y d T
  have e := (p.layout (frame z i) x).2.2 t (j-a) (by unfold a;omega)
  rw [show a+(j-a)=j by omega,← Ruler.add] at e
  exact e.trans (blank stop _ _ hi)

/-- One source suffices for every depth. Each pair can require a different
receiver, but neither background depends on the receiver or phase. -/
theorem unbounded (e : Edge x a) (stop : ∀ j>b, x j=false) :
    ∃ r, Front.Rays x 1 r ∧ ∀ k, ∃ i j, i<j ∧ j<2^(2*k+1) ∧
      let u := frame x i
      let v := frame x j
      let d := r (2*k)
      let T := 2^(2*k+1)
      Match u v d (2*k) ∧ Test u v d T ∧ k≤index u v d T := by
  obtain ⟨r,h,_⟩ := Front.finite e stop 1 (by decide)
  exact ⟨r,h,fun k => deep (Sense.level h (2*k))⟩

end Rule30.Transit.West
