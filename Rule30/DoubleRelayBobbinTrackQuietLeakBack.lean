import Rule30.DoubleRelayBobbinTrackQuietLeakPhase

/-! Moving-frame aliases in reverse. Agreement sufficiently far
east at initialization makes every matched command a signed copy of
the same initial ray. No timing convention before the matching row
is needed. This includes preparations with a different warmup. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Leak
open TrackBeacon (clock pair)
set_option Elab.async false

def eastFinite (x : Row) := ∃b,∀i>b,x i=false

structure Aligned (x : Row) (t : Nat) (j : Int) (k : Nat) (b : Bool) : Prop where
  finite : eastFinite x
  bit : run x t j=b
  strip : ∀i>j,run x t i=pair (clock.tap (k+1)+(i-j))

variable {x y : Row} {t k : Nat} {j : Int} {u v : Bool}

theorem compare (a : Aligned x t j k u) (b : Aligned y t j k v) (s : Nat) :
    (∀i>j-↑t+↑s,run x s i=run y s i) ∧
    (run x s (j-↑t+↑s) ^^ run y s (j-↑t+↑s))=(u ^^ v) := by
  by_cases h : x=y
  · subst y
    rw [←a.bit,←b.bit]
    simp
  obtain ⟨p,g⟩ := a.finite
  obtain ⟨q,f⟩ := b.finite
  obtain ⟨m,d⟩ := exists_rightmost (r:=max p q) h
    (fun i l => (g _ (by omega)).trans (f _ (by omega)).symm)
  have e := d.after t
  have w := d.after s
  have l : m+↑t≤j := by
    by_cases l : j<m+↑t
    · exact False.elim (e.1 ((a.strip _ l).trans (b.strip _ l).symm))
    omega
  refine ⟨fun i z => w.2 i (by omega),?_⟩
  rw [←a.bit,←b.bit]
  by_cases g : m+↑t=j
  · rw [show j-↑t+↑s=m+↑s by omega,←g]
    exact (show ∀a b c d : Bool,a≠b → c≠d → (a ^^ b)=(c ^^ d) by decide) _ _ _ _ w.1 e.1
  rw [w.2 _ (by omega),e.2 _ (by omega),Bool.xor_self,Bool.xor_self]

theorem persistent (a : Aligned x t j k u) (b : Aligned y t j k v) (e : u≠v)
    (s : Nat) : Rightmost (run x s) (run y s) (j-↑t+↑s) := by
  have d := compare a b s
  refine ⟨fun g => ?_,d.1⟩
  have f := d.2
  rw [g,Bool.xor_self] at f
  exact e ((show ∀a b : Bool,false=(a ^^ b) → a=b by decide) _ _ f)

def rewind (k t : Nat) := 2^(k+2)-t%2^(k+2)
def model (t : Nat) (j : Int) (k : Nat) : Row :=
  fun i => clock.row (rewind k t) (clock.tap (k+1)+(i-(j-↑t)))
def mask (k t : Nat) := clock.row (rewind k t) (clock.tap (k+1))

private theorem shifted (t : Nat) (j : Int) (k s : Nat) (i : Int) :
    run (model t j k) s i=run (clock.row (rewind k t)) s (clock.tap (k+1)+(i-(j-↑t))) := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem reference (t : Nat) (j : Int) (k : Nat) : Aligned (model t j k) t j k false := by
  have e (i : Int) (l : j≤i) : run (model t j k) t i=pair (clock.tap (k+1)+(i-j)) := by
    have h := clock.periodic 0 (k+2) (t/2^(k+2)+1) (clock.tap (k+1)+(i-j))
      (by have e : clock.tap (k+2)<clock.tap (k+1) := clock.decrease (k+1);omega)
    have g : 0+2^(k+2)*(t/2^(k+2)+1)=rewind k t+t := by
      rw [Nat.mul_succ,rewind]
      have := Nat.mod_add_div t (2^(k+2))
      have := Nat.mod_lt t (Nat.two_pow_pos (k+2))
      omega
    rw [g,clock.add,clock.zero,show clock.P=1 by rfl,Nat.one_mul,Ruler.frame] at h
    rw [shifted,show clock.tap (k+1)+(i-(j-↑t))=clock.tap (k+1)+(i-j)+↑t by omega]
    exact h
  constructor
  · refine ⟨j-↑t-clock.tap (k+1),fun i l => ?_⟩
    rw [model,clock.fixed _ _ (show (0:Int)≤_ by omega)]
    exact decide_eq_false (by omega)
  · rw [e j (Int.le_refl _),Int.sub_self,Int.add_zero]
    exact Quiet.reference k
  exact fun i l => e i (by omega)

theorem preload (a : Aligned x t j k u) :
    (∀i>j-↑t,x i=model t j k i) ∧ (x (j-↑t) ^^ mask k t)=u := by
  have h := compare a (reference t j k) 0
  simp only [Int.natCast_zero,Int.add_zero,run,Bool.xor_false] at h
  refine ⟨h.1,?_⟩
  have f := h.2
  rwa [model,Int.sub_self,Int.add_zero] at f

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Leak
