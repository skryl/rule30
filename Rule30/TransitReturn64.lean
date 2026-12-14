import Rule30.TransitReturnLibrary

/-!
The abstract controller return criterion is also exact on a single
autonomous orbit when controller and storage together use at most four
consecutive cells. Each exterior is independent of the storage data and
all of its cells return after every 64 ticks.
-/
namespace Rule30.Controlled.Exact.Lift.Library
open Arithmetic Codes
open Transit (X steps path seed)

variable {f g : Transform} {n m : Nat}

theorem unique (a b : Key) : Same 4 (operation a) (operation b) ↔ a=b := by
  constructor
  · intro h
    have e : Agree 12 a.val.testBit b.val.testBit := (mask_same id).mp h
    have q := numeric.mpr e
    rw [representative (show a.val < 2^12 from a.isLt),
      representative (show b.val < 2^12 from b.isLt)] at q
    exact Fin.ext q
  rintro rfl
  exact Same.refl _ _

theorem keys (h : Profile .clear 4 f) : ∃ k, Same 4 (operation k) f := by
  obtain ⟨a,p⟩ := mask_all (u:=id) (fun _ _ _ _ => rfl) h.tri
    (recorded 4 []) ((flat_iff h.tri).mp h.flat)
  let k : Key := ⟨StripBits.number a 12,StripBits.small _ _⟩
  have e : Agree (offset 4) k.val.testBit a := StripBits.label a 12
  exact ⟨k,fun x i lt => ((mask_same id).mpr e x i lt).trans (p x i lt)⟩

theorem complete (size : n≤4) (h : Profile .clear n f) :
    ∃ k, Same n (scan (path (program k) 64)) f := by
  obtain ⟨k,b⟩ := keys (h.clip 4)
  exact ⟨k,fun x i lt => ((correct k).trans b x i (by omega)).trans (clip_same n f x i lt)⟩

/-- A literal readout of every pass on one uninterrupted Rule 30 run. -/
theorem physical (size : n≤4) (h : Profile .clear n f) :
    ∃ y : X, Transit.Time.Short y 73 ∧ steps y 64 = y ∧
      ∀ (a : Tape) (k i : Nat), i<n →
        run (seed n y a) (64*k) (↑(64*k)-(i:Int)) = iterate f k a i := by
  obtain ⟨k,e⟩ := complete size h
  refine ⟨program k,short _,returns _,fun a t i lt => ?_⟩
  rw [registered (returns k) _ _ _ _ lt]
  exact e.iter (packet _) _ _ _ lt

/-- The controller follows f on all states. At each first return from
x, the register runs g once on its entire m-bit contents. -/
def Supplies (n m : Nat) (f : Transform) (x : Tape) (g : Transform) (y : X) :=
  steps y 64 = y ∧
    (∀ a i, i<n → run (seed (n+m) y a) 64 (64-(i:Int)) = f a i) ∧
    ∀ a k i, i<n+m →
      let t := 64 * (period f x n * k)
      run (seed (n+m) y (join n x a)) t (↑t-(i:Int)) = join n x (iterate g k a) i

theorem supply (size : n+m≤4) (h : Profile .clear n f) (x : Tape)
    (u : Profile (report (tap f x) n).phase m g) :
    ∃ k, Supplies n m f x g (program k) := by
  rw [← status_clear] at u
  obtain ⟨a,p,e,r⟩ := extend_return h x u
  obtain ⟨k,d⟩ := complete size p
  let y := program k
  have sc : Same n (scan (path y 64)) f :=
    fun b i lt => (d b i (by omega)).trans (e b i lt)
  refine ⟨k,returns _,fun b i lt => ?_,fun b j i lt => ?_⟩
  · exact (Transit.register _ _ _ 64 _ (show i<n+m by omega)).trans (sc _ _ lt)
  dsimp only
  rw [← sc.period (packet _) x (Nat.le_refl _)]
  have q := physical_cycle (returns k) x b n m j i lt
  apply q.trans
  have r' := (d.descend p.tri x).trans r
  have v := ((clear_iff (n:=n+m) (packet _)).mpr
    (d.symm.flat p.flat)).descend (n:=n) (m:=m) x
  have w := r'.iter v.tri b j
  simp only [join]
  split
  · rfl
  exact w _ (by omega)

theorem required (size : n+m≤4) (u : Unitriangular g) (x : Tape)
    (y : X) (q : Supplies n m f x g y) :
    Profile (report (tap f x) n).phase m g := by
  rw [← status_clear]
  apply require_profile u x
  refine ⟨path y 64,?_,fun a i lt => ?_,fun a k i lt => ?_⟩
  · rw [Transit.Integrals.path_length]
    apply Nat.mod_eq_zero_of_dvd
    exact Nat.pow_dvd_pow 2 (show n+m≤6 by omega)
  · exact (Transit.register _ _ _ 64 _ (show i<n+m by omega)).symm.trans (q.2.1 a i lt)
  exact (registered q.1 _ _ _ _ lt).symm.trans (q.2.2 a k i lt)

/-- All three conditions agree, even if an alternative exterior may
occupy an arbitrarily long finite patch. -/
theorem physical_iff (size : n+m≤4) (h : Profile .clear n f) (u : Unitriangular g)
    (x : Tape) :
    (∃ y, Supplies n m f x g y) ↔ Profile (report (tap f x) n).phase m g := by
  constructor
  · exact fun ⟨y,q⟩ => required size u x y q
  intro q
  obtain ⟨k,r⟩ := supply size h x q
  exact ⟨_,r⟩

end Rule30.Controlled.Exact.Lift.Library
