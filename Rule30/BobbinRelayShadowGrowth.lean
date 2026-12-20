import Rule30.BobbinRelayShadowClock

/-!
A fixed pair of literal inputs chooses whether the single-cell clock
has already doubled at each of its unboundedly many doubling stages.
A shared schedule also exposes the AND on a raw cell in each window.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Shadow
open RingScan
set_option Elab.async false

/-- A period longer than two must contain a zero followed two places
later by a one. -/
theorem rise {x : Tape} {b p : Nat} (r : Repeats x b p)
    (least : Least x p) (long : 2<p) :
    ∃ i, b≤i ∧ i<b+p ∧ x i=false ∧ x (i+2)=true := by
  apply Classical.byContradiction
  intro bad
  have down (i : Nat) (lo : b≤i) (e : x i=false) : x (i+2)=false := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases lt : i < b+p
      · exact Bool.eq_false_iff.mpr (fun h => bad ⟨i,lo,lt,e,h⟩)
      have en : x (i-p)=false := (r (i-p) (by omega)).symm.trans
        (by rw [Nat.sub_add_cancel (by omega),e])
      have h := ih (i-p) (by omega) (by omega) en
      rw [show i+2=i-p+2+p by omega,r _ (by omega),h]
  have twice (i : Nat) (lo : b≤i) (e : x i=false) (k : Nat) : x (i+2*k)=false := by
    induction k with
    | zero => exact e
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc]; exact down _ (by omega) ih
  have short : Eventual x 2 := by
    refine ⟨b,?_⟩
    intro i lo
    cases h : x i
    · exact down _ lo h
    · cases f : x (i+2)
      · have u := twice _ (by omega) f (p-1)
        rw [show i+2+2*(p-1)=i+p+p by omega,r _ (by omega),r _ lo,h] at u
        contradiction
      rfl
  have := least.2.2 2 (by decide) short
  omega

theorem pulse {n : Nat} (d : single.Doubles n) (long : 2 < single.size n) :
    ∃ i, single.edge (n+1)+2 ≤ i ∧ i < single.edge (n+1)+2*single.size n+2 ∧
      ∀ a b : Bool, view a b n i=(a && b) := by
  have start := edge_order single (show n ≤ n+1 by omega)
  have e := ring single n
  have w := space n
  have l := sufficient single (n+1)
  obtain ⟨k,lo,hi,off,on⟩ := rise (e.stable.later start) e.least long
  have flip := contrast d (show single.edge n≤k by omega) off
  cases z : single.tape (n+1) k
  · refine ⟨k+2,by omega,by omega,fun a b => ?_⟩
    rw [reads a b n _ (by omega) (by omega),on,Nat.add_sub_cancel,z]
    cases a <;> cases b <;> rfl
  · rw [z] at flip
    refine ⟨k+2+single.size n,by omega,by omega,fun a b => ?_⟩
    rw [reads a b n _ (by omega) (by omega),e.stable _ (by omega),on,
      show k+2+single.size n-2=k+single.size n by omega,flip]
    cases a <;> cases b <;> rfl

private theorem copy {x y : Tape} {b p c : Nat} (seen : Seen x b p)
    (agree : ∀ i<2*p,y (c+i)=x (b+i)) : Seen y c p := by
  refine ⟨seen.1,fun i hi => ?_,fun q pos lt => ?_⟩
  · rw [Nat.add_assoc,agree _ (by omega),agree _ (by omega),←Nat.add_assoc,seen.2.1 i hi]
  · obtain ⟨i,hi,ne⟩ := seen.2.2 q pos lt
    refine ⟨i,hi,?_⟩
    rw [Nat.add_assoc,agree _ (by omega),agree _ (by omega),←Nat.add_assoc]
    exact ne

theorem periods (a b : Bool) {n : Nat} (d : single.Doubles n) :
    Seen (view a b n) (single.edge (n+1)+2)
      (if a && b then single.size n else 2*single.size n) := by
  have w := space n
  have l := sufficient single (n+1)
  have e := edge_order single (show n ≤ n+1 by omega)
  cases z : a && b
  · simp only [Bool.false_eq_true,if_false]
    have next := ring single (n+1)
    have m := detected next.stable next.least
    rw [d] at m
    apply copy m
    intro i hi
    rw [reads _ _ _ _ (by omega) (by omega),z,
      show single.edge (n+1)+2+i-2=single.edge (n+1)+i by omega]
    rfl
  · simp only [if_true]
    have old := ring single n
    have m := detected (old.stable.later (show single.edge n ≤ single.edge (n+1)+2 by omega)) old.least
    apply copy m
    intro i hi
    rw [reads _ _ _ _ (by omega) (by omega),z]
    rfl

theorem repeated (k : Nat) :
    let n := single.stage k
    let p := 3*2^k
    ∃ i, single.edge (n+1)+2 ≤ i ∧ i < single.edge (n+1)+2*p+2 ∧
      ∀ a b : Bool,
        run (row (load a b dark)) (tick n) (↑(tick n)-↑i)=(a && b) ∧
        Seen (view a b n) (single.edge (n+1)+2) (if a && b then p else 2*p) := by
  dsimp only
  obtain ⟨size,d⟩ := rank single k
  have h : 0 < 2^k := Nat.pow_pos (by decide)
  rw [←size]
  obtain ⟨i,lo,hi,raw⟩ := pulse d (by omega)
  refine ⟨i,lo,hi,fun a b => ⟨?_,periods a b d⟩⟩
  simpa only [view,output,atTime,Cascade.frame,Int.zero_add] using raw a b

end Rule30.ForwardLoom.Bobbin.Relay.Shadow
