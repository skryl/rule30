import Rule30.TwoSixPilotLimit

/-!
Even an arbitrarily long finite raw-ray match cannot replace
unbounded pilot precision. After fixing a low ray prefix, every
finite continuation occurs at a later tick in the same clock
residue class. A sparse checker can escape this obstruction by
obtaining its full input, however long, from the pilot.
-/
namespace Rule30.Two.Six.Pilot.Limit
open Arithmetic (Tape Agree)
open Ray.Field (Board Calibrated)
open Transit.Post (ray rays)
open Ray (bank)

theorem direct {w : List Bool} (a : 5<w.length) (t i : Nat) (l : i<w.length) :
    ((install w).after t).read i=bank (Ray.Stored.phase w+offset w+t) (ray i) := by
  let b := Ray.Stored.phase w+offset w
  have r := higher l
  have g : ∀ j≥ray i,(install w).row j=bank b j := fun j z =>
    installed a j (Int.le_trans r z)
  have h := calibrated a
  rw [Board.read,h.stable,h.agreement b i g,bank,Ruler.add]
  exact Ruler.same g _ _ (Int.le_refl _)

theorem early {w : List Bool} {i : Nat} (l : i<w.length) :
    bank (Ray.Stored.phase w) (ray i)=w[i] := by
  have k := (Ray.lock 0 (fun j => w[j]?.getD false) w.length).2 i l
  simp only [Nat.zero_add,Ray.raw,List.getElem?_eq_getElem l,Option.getD_some] at k
  exact k

theorem same_width (k t : Nat) : ((board table (yes k)).after t).width=
    ((board table (no k)).after t).width := by
  simp only [board,Board.after,width,Ray.Field.board,Ray.Field.depth,width_eq]

theorem same_pilot (k t : Nat) :
    Agree (common k) (read ((board table (yes k)).after t)) (read ((board table (no k)).after t)) := by
  intro i l
  have a := Nat.lt_of_lt_of_le l (enough k)
  have b := a
  rw [width_eq] at b
  rw [board,board,preserved (long ..) t i a,preserved (long ..) t i b]
  exact same_bit l

theorem same_raw (k t : Nat) :
    Agree (common k) ((board table (yes k)).after t).read ((board table (no k)).after t).read := by
  let w := Log.input table (yes k)
  let v := Log.input table (no k)
  have e : (Ray.Stored.phase w)%2^common k=(Ray.Stored.phase v)%2^common k := by
    apply Ray.Boundary.congruent
    intro i l
    have a := Nat.lt_of_lt_of_le l (enough k)
    have b := a
    rw [width_eq] at b
    exact (early a).trans ((same_bit l).trans (early b).symm)
  have g : offset w=offset v := by
    simp only [offset,Ray.Field.board,Ray.Field.depth,w,v,width_eq]
  intro i l
  have a := Nat.lt_of_lt_of_le l (enough k)
  have b := a
  rw [width_eq] at b
  rw [board,board,direct (long ..) t i a,direct (long ..) t i b,
    Ray.Boundary.reduce _ _ (rays.earlier l),Ray.Boundary.reduce _ (Ray.Stored.phase (Log.input table (no k))+offset (Log.input table (no k))+t) (rays.earlier l)]
  change bank ((Ray.Stored.phase w+offset w+t)%2^common k) _=
    bank ((Ray.Stored.phase v+offset v+t)%2^common k) _
  rw [g,Nat.add_mod _ t,Nat.add_mod (Ray.Stored.phase v+offset v) t,Nat.add_mod (Ray.Stored.phase w),
    Nat.add_mod (Ray.Stored.phase v),e]

theorem extension {s : Board} {v : Tape} {k : Nat}
    (h : Calibrated s) (a : Agree k s.read v) (n : Nat) :
    ∃ d, Agree n (s.after (2^k*d)).read v := by
  let f := fun i => v (k+i)
  obtain ⟨_,u⟩ := h.rays.finds k 0 n f
  refine ⟨Transit.Front.find s.row 1 s.tap k 0 f n,?_⟩
  intro i l
  by_cases b : i<k
  · rw [Log.keep h b,a i b]
  rw [show i=k+(i-k) by omega,Log.probe h]
  exact u _ (by omega)

/-- An acceptance can use any finite raw prefix, a fixed number of pilot
bits, a width lower bound and the corresponding low width residue. -/
def Limited (k : Nat) (D : Board → Prop) :=
  ∀ s, Calibrated s → D s → ∃ n, ∀ u, Calibrated u → s.width≤u.width →
    s.width%2^(k+1)=u.width%2^(k+1) →
    Agree k (read s) (read u) → Agree n u.read s.read → D u

theorem transferred {D : Board → Prop} {k n : Nat} (a : Limited n D) (l : n≤common k)
    (t : Nat) (g : D ((board table (yes k)).after t)) :
    ∃ u, D ((board table (no k)).after u) := by
  let s := (board table (yes k)).after t
  let b := (board table (no k)).after t
  have c : Calibrated b := (calibrated_board ..).after _
  obtain ⟨j,v⟩ := a s ((calibrated_board ..).after _) g
  have e : Agree n b.read s.read := fun i y => (same_raw k t i (Nat.lt_of_lt_of_le y l)).symm
  obtain ⟨d,r⟩ := extension c e j
  refine ⟨t+2^n*d,?_⟩
  rw [←Log.after_add]
  apply v (b.after (2^n*d)) (c.after _) _ _ _ r
  · rw [show s.width=b.width from same_width k t]
    simp only [Board.after];omega
  · rw [show s.width=b.width from same_width k t]
    simp only [Board.after]
    rw [show 2*(2^n*d)=2^(n+1)*d by rw [Nat.pow_succ];ac_rfl,Nat.add_mul_mod_self_left]
  rw [invariant c]
  exact fun i y => same_pilot k t i (Nat.lt_of_lt_of_le y l)

theorem unbounded (n : Nat) (D : Board → Prop) (a : Limited n D) :
    ¬∀ c, HaltsHere c ↔ ∃ t, D ((board table c).after t) := by
  intro h
  obtain ⟨t,g⟩ := (h (yes n)).mp (positive n)
  exact negative n ((h (no n)).mpr (transferred a (by unfold common;omega) t g))

end Rule30.Two.Six.Pilot.Limit
