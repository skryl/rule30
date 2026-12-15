import Rule30.TransitBracketBell

/-!
A test can inspect the complete future relative to its current
position. Inside a strip the test is applied at every available
position. The strip starts at one site and widens to w cells,
clipped at the speed-one front. Taking w=1 gives the exact ray.
-/
namespace Rule30.Transit.Bracket
open ForwardSlice (site Legal)

abbrev Movie := Nat → Int → Bool
abbrev Sensor := Nat → Nat → Movie → Prop

def scan (p q w m : Nat) (o : Int) (A : Sensor) (x : Row) :=
  ∃ t k, k≤slope p q t ∧ slope p q t<k+w ∧
    A k (t%m) (fun n j => run x (t+n) (o-↑k+t+j))

def watch (p q m : Nat) (o : Int) (A : Sensor) (x : Row) :=
  ∃ t, A (slope p q t) (t%m)
    (fun n j => run x (t+n) (site o (slope p q) t+j))

variable {α : Type} {f : Plan α} {p q w m L : Nat} {A : Sensor} {o : Int}

theorem legal (h : 0<p) (u : q≤2*p) : Legal (slope p q) := by
  refine ⟨by simp [slope],?_⟩
  intro t
  rw [slope,slope,Nat.succ_mul]
  constructor
  · exact (Nat.le_div_iff_mul_le h).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.le_add_right ..))
  have r : t*q<(t*q/p+1)*p :=
    (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul h,show (t*q/p+2).succ=t*q/p+1+2 by omega,Nat.add_mul]
  omega

theorem one (x : Row) : scan p q 1 m o A x ↔ watch p q m o A x := by
  constructor
  · rintro ⟨t,k,l,h,v⟩
    rw [show k=slope p q t by omega] at v
    exact ⟨t,v⟩
  rintro ⟨t,v⟩
  exact ⟨t,_,Nat.le_refl _,Nat.lt_succ_self _,v⟩

theorem strip (h : 0<p) (x : Row) :
    scan p q w m o A x ↔
      across p q (w*p) m (fun k c y => A k c (future o k y)) x := by
  have e (t k : Nat) : Band p q (w*p) t k ↔ k≤slope p q t ∧ slope p q t<k+w := by
    rw [Band,←Nat.add_mul,slope,Nat.le_div_iff_mul_le h,Nat.div_lt_iff_lt_mul h]
  unfold scan across
  simp only [e,and_assoc,show ∀ k t, future o k (Ruler.frame x t)=
    fun n j => run x (t+n) (o-↑k+t+j) from
      fun k t => funext fun n => funext fun j => raw o (fun _ => k) x t n j]

theorem Plan.bracket.noStrip (a : f.bracket m L) (h : 0<p) (e : L*q≤w*p)
    (o : Int) (A : Sensor) : ¬(∀ x, f.positive x ↔ scan p q w m o A (f.row x)) := by
  intro g
  apply a.reject (p:=p) e
  exact ⟨fun k c y => A k c (future o k y),fun x => (g x).trans (strip h _)⟩

theorem Plan.bracket.noSensor (a : f.bracket m L) (h : 0<p) (e : L*q≤p)
    (o : Int) (A : Sensor) : ¬(∀ x, f.positive x ↔ watch p q m o A (f.row x)) := by
  intro g
  apply a.noStrip h (w:=1) (by rwa [Nat.one_mul]) o A
  exact fun x => (g x).trans (one _).symm

end Rule30.Transit.Bracket
