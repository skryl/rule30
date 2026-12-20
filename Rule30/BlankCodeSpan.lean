import Rule30.BlankCodeFinite

/-!
For a finite seed, eventually even a growing alphabet word cannot
occur twice in a legal two-word tiling. Counting from one end to the
other then gives the exact optimal width.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

structure Whole (x : Row) (b c : Int) : Prop where
  first : Edge x b
  high : x c=true
  ends : ∀ i : Int, c<i → x i=false

theorem Whole.ordered (f : Whole x b c) : b≤c := by
  by_cases l : c<b
  · have e := f.high
    rw [f.first.2 _ l] at e; contradiction
  omega

theorem Whole.finite (f : Whole x b c) : Ends x :=
  ⟨c+1,fun i h => f.ends i (by omega)⟩

theorem Whole.after (f : Whole x b c) (t : Nat) :
    Whole (run x t) (b-↑t) (c+↑t) := by
  induction t with
  | zero => simpa [run] using f
  | succ t ih =>
    refine ⟨f.first.after _,?_,fun i l => ?_⟩
    · rw [run,step,localRule,show c+↑(t+1)-1=c+↑t by omega,ih.high,
        ih.ends _ (by omega),ih.ends _ (by omega)]
      rfl
    rw [run,step,localRule,ih.ends _ (by omega),ih.ends _ (by omega),ih.ends _ (by omega)]
    rfl

theorem Whole.encode (f : Whole x b c) (l : c<b+↑m) :
    Tiled m (fromEdge x b) x := by
  refine ⟨b,Counter.one,fun i => ?_⟩
  have o := f.ordered
  have pos : 0<(m:Int) := by omega
  rw [code,Counter.one]
  by_cases lo : i<b
  · have neg := (Int.ediv_lt_iff_lt_mul pos).mpr (show i-b<0*↑m by rw [Int.zero_mul];omega)
    rw [f.first.2 _ lo,decide_eq_false (by omega),Bool.false_and]
  by_cases hi : i-b<↑m
  · rw [Int.ediv_eq_zero_of_lt (by omega) hi,Int.emod_eq_of_lt (by omega) hi,
      decide_eq_true rfl,Bool.true_and,fromEdge,show b+(i-b)=i by omega]
  have le := (Int.le_ediv_iff_mul_le pos).mpr (show 1*↑m≤i-b by rw [Int.one_mul];omega)
  rw [f.ends _ (by omega),decide_eq_false (by omega),Bool.false_and]

theorem Layout.repeated (q : Layout m x b s) (f : Whole x b c)
    (p : 0<m) (l : b+↑m≤c) (h : Last m (fromEdge x b) d) : b+↑m+d≤c := by
  let k := (c-b)/↑m
  let i := (c-b)%↑m
  have pos : 0<(m:Int) := by omega
  have r := q k i (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ pos)
  have eq : b+k*↑m+i=c := by
    unfold k i
    rw [Int.add_assoc,Int.mul_comm,Int.ediv_add_emod]; omega
  rw [eq,f.high,eq_comm,Bool.and_eq_true] at r
  have z := q k d h.lo h.hi
  rw [r.1,Bool.true_and,show x (b+d)=true from h.on] at z
  have k1 : 1≤k := (Int.le_ediv_iff_mul_le pos).mpr (by rw [Int.one_mul];omega)
  have u := Int.mul_le_mul_of_nonneg_right k1 (show 0≤(m:Int) by omega)
  rw [Int.one_mul] at u
  by_cases g : c<b+k*↑m+d
  · rw [f.ends _ g] at z; contradiction
  omega


end Rule30.BlankCode
