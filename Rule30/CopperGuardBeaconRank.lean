import Rule30.CopperGuardBeaconResult

/-!
The rank can be recovered from the moving row using just the
low rank bits. This tests no candidate tape. The flag is then
the raw value at the very next tap.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock)
open Queue.Binary (age)

variable (c : Clock)

def aligned (x : Row) (k : Nat) :=
  c.matchesAt x (c.row (due c k [])) (k+1)

def raised (x : Row) := ∃ k, aligned c x k=true ∧ x (c.tap (k+1))=true

theorem rank (j : Nat) (u : Word) (k : Nat) :
    aligned c (c.row (due c j u)) k=true ↔ j=k := by
  rw [aligned,c.residue]
  constructor
  · intro h
    have a (i : Nat) (e : i≤j) (f : i≤k) : age j u%2^(i+1)=age k []%2^(i+1) := by
      apply (cancel (r:=bias c i)).mp
      have g : 2^(i+1) ∣ 2^(k+1) := Nat.pow_dvd_pow _ (by omega)
      rw [←low c e,←low c f,←Nat.mod_mod_of_dvd _ g,h,Nat.mod_mod_of_dvd _ g]
    rcases Nat.le_total j k with l|l
    · have e := (a j (Nat.le_refl _) l).symm
      rw [Queue.Binary.digit] at e
      exact (GuardSentinel.rankFixed e).symm
    have e := a k l (Nat.le_refl _)
    rw [Queue.Binary.digit] at e
    exact GuardSentinel.rankFixed e
  rintro rfl
  rw [due,due,cancel,Queue.Binary.digit,Queue.Binary.digit]

theorem signal (k : Nat) (v : Word) :
    raised c (c.row (due c k v)) ↔ v.headD true=true := by
  constructor
  · rintro ⟨j,h,a⟩
    obtain rfl := (rank c _ _ _).mp h
    exact (rawHead c _ _).symm.trans a
  intro e
  exact ⟨_,(rank c _ _ _).mpr rfl,(rawHead c _ _).trans e⟩

variable (p : CTS.Program) (w : Word)
open GuardSentinel (film)

theorem raisedIff {k u : Nat} (a : Visit p w k u) :
    raised (board p w) (film p w u) ↔ high p w k u := by
  have b (j : Nat) : aligned (board p w) (film p w u) j=true ↔ k=j := by
    rw [GuardSentinel.real,(authentic p w a).2]
    exact rank _ _ _ _
  constructor
  · rintro ⟨j,h,e⟩
    obtain rfl := (b _).mp h
    exact e
  intro e
  exact ⟨_,(b _).mpr rfl,e⟩

end Rule30.Copper.GuardBeacon
