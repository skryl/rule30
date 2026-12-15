import Rule30.DoublePortProbe
import Rule30.DoublePortLive

/-!
Exact local comparisons on signed amounts. At fixed coefficients a
nonzero linear combination always has a finite moving witness. Zero
has such a witness precisely when the 32-command drift vanishes.
In that case the complete integer value has a finite local reader.
-/
namespace Rule30.Double.Depth.Signed
open Ruler
open Mask (Table)

def score (i j : Int) (s : State) := i*s.b+j*s.c

variable (m : Table) (s : State) (i j : Int)

theorem score_block (q : Int) :
    score i j (Mask.atTime m s (32*q))=score i j s-(30*i+16*j)*q := by
  rw [Mask.atTime_block,score,score]
  dsimp only
  rw [Int.mul_sub,Int.mul_sub,Int.add_mul,Int.mul_comm 30 i,Int.mul_comm 16 j,
    Int.mul_assoc i,Int.mul_assoc j]
  omega

/-- A trial which uses only the six initial taps and the permanent
record. No measurement below the end of the record is necessary. -/
def weigh (x : Row) (h : Nat) : Option Int :=
  let d := wait x
  (fetch (frame x (64*d)) h).map fun u =>
    score i j (Mask.atTime u.1 u.2 (-↑d))

theorem weigh_local {x y : Row} {h : Nat} (a : ∀ r≥ -(↑(budget h):Int), x r=y r) :
    weigh i j x h=weigh i j y h := by
  rw [weigh,weigh,wait_same a (by omega),fetch_local (Ruler.same a _)]

private theorem weigh_master (d : 30*i+16*j=0) (h n : Nat) :
    weigh i j (frame (master m s) (64*n)) h =
    if (bits m s).length≤h then some (score i j (Mask.atTime m (anchor m s) n))
    else none := by
  let u := wait (frame (master m s) (64*n))
  let t := 64*n+64*u
  have a : 4096 ∣ t := wait_dvd _ _ (initial m s) n
  rw [weigh,← add,fetch_aligned m s h t a]
  split
  · obtain ⟨k,e⟩ := a
    unfold t at e
    have r : (n:Int) = -↑u+32*(2*↑k) := by omega
    change some (score i j (Mask.atTime m (anchor m s) (-↑u)))=_
    rw [r,← Mask.atTime_add,score_block,d,Int.zero_mul,Int.sub_zero]
  rfl

/-- For instance i=8 and j=−15 give an exact signed difference. -/
theorem weigh_result (d : 30*i+16*j=0) (h n : Nat) :
    weigh i j (frame (install m s) (64*n)) h =
    if (bits m s).length≤h then some (score i j (Mask.atTime m s n)) else none := by
  rw [install,← add,← Nat.mul_add,weigh_master m s i j d,
    Int.natCast_add,← Mask.atTime_add,forward]

/-- A positive test by successive finite observations. The width of
a successful observation can depend on the input and command date. -/
def witnessed (f : State → Prop) :=
  ∃ test : Row → Nat → Bool,
    (∀ h x, localAt (fun y => test y h) x) ∧
    ∀ m s (n : Nat), (∃ h, test (frame (install m s) (64*n)) h=true) ↔
      f (Mask.atTime m s n)

theorem zero_iff : witnessed (fun s => score i j s=0) ↔ 30*i+16*j=0 := by
  constructor
  · rintro ⟨test,finite,spec⟩
    have z := (spec Mask.base (start 0) 0).mpr (by
      simp only [Int.natCast_zero,Mask.atTime_zero,score,start,Int.mul_zero,Int.zero_add])
    rw [Nat.mul_zero,origin] at z
    obtain ⟨h,a⟩ := z
    obtain ⟨w,g⟩ := finite h (install Mask.base (start 0))
    obtain ⟨n,p,r⟩ := returns Mask.base (start 0) w
    have b := (spec Mask.base (start 0) (64*n)).mp ⟨h,(g _ r).trans a⟩
    rw [show (↑(64*n:Nat):Int)=32*(2*↑n) by omega,score_block] at b
    have e : (30*i+16*j)*(2*↑n)=0 := by simp [score,start] at b;omega
    exact (Int.mul_eq_zero.mp e).resolve_right (by omega)
  intro d
  refine ⟨fun x h => decide (weigh i j x h=some 0),?_,?_⟩
  · intro h x
    exact ⟨-↑(budget h),fun y a => by dsimp only; rw [weigh_local i j a]⟩
  intro m s n
  simp only [weigh_result m s i j d,decide_eq_true_eq]
  constructor
  · rintro ⟨h,a⟩
    split at a
    · exact Option.some.inj a
    contradiction
  exact fun e => ⟨(bits m s).length,by rw [if_pos (Nat.le_refl _),e]⟩

def evidence (x : Row) (h k : Nat) :=
  match probe x h k with
  | none => false
  | some (_,r) => decide (score i j r % ((4*2^k:Nat):Int)≠0)

private theorem congr_score (k : Nat) :
    let w := ((4*2^k:Nat):Int)
    score i j (residue k s)%w=score i j s%w := by
  dsimp only [score,residue]
  rw [Int.add_emod,Int.add_emod (i*s.b),Int.mul_emod,Int.mul_emod j,Int.mul_emod i s.b,
    Int.mul_emod j s.c,Int.emod_emod,Int.emod_emod]

theorem evidence_iff (h k n : Nat) :
    evidence i j (frame (install m s) (64*n)) h k=true ↔
      (bits m s).length≤h ∧ score i j (Mask.atTime m s n) % ((4*2^k:Nat):Int)≠0 := by
  rw [evidence,probe_result]
  by_cases e : (bits m s).length≤h
  · simp only [if_true,congr_score,e,decide_eq_true_eq,true_and]
  simp [e]

private theorem enough_digits (z : Int) (h : Nat) (p : z≠0) (big : z.natAbs.log2+1≤h) :
    z%((4*2^h:Nat):Int)≠0 := by
  intro e
  have d := Int.natAbs_dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero e)
  rw [Int.natAbs_ofNat] at d
  have l := Nat.le_of_dvd (Int.natAbs_pos.mpr p) d
  have u := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=z.natAbs))
    (Nat.pow_le_pow_right (by decide : 0<2) big)
  omega

/-- This includes B≠0, C≠0 and B≠C. On nonzero instances
increasing the trial bound always terminates. -/
theorem nonzero : witnessed (fun s => score i j s≠0) := by
  refine ⟨fun x h => evidence i j x h h,?_,?_⟩
  · intro h x
    refine ⟨-↑(reach h h),?_⟩
    intro y a
    dsimp only
    rw [evidence,evidence,probe_local a]
  intro m s n
  simp only [evidence_iff]
  constructor
  · rintro ⟨h,_,g⟩ e
    exact g (by rw [e,Int.zero_emod])
  intro p
  exact ⟨max (bits m s).length ((score i j (Mask.atTime m s n)).natAbs.log2+1),
    Nat.le_max_left _ _,enough_digits _ _ p (Nat.le_max_right _ _)⟩

end Rule30.Double.Depth.Signed
