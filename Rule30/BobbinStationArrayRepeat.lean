import Rule30.BobbinStationArrayRank

/-!
The earliest changed member of a simultaneous write controls its
local watch in every subsequent copy. The single observed bit on
the western edge also distinguishes every pair of replacement masks,
even after an earlier difference has propagated across other cells.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Array
open Flight (span site)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def sample (m n r i : Nat) (f : Nat → Row) : Row :=
  fun j => f (check m r i) (site m n r j)

variable (m n k r : Nat) (s : List Bool) (p q : Bool)
variable {i : Nat} {x y : Row}

theorem later (bound : depth s≤m) (lt : k<r)
    (d : Rightmost x y (address m n k s i)) :
    Rightmost (sample m n r i (experiment (input m n s p q) x (instant m k s)))
      (sample m n r i (experiment (input m n s p q) y (instant m k s))) (-272) := by
  let u := check m r i
  have before : instant m k s≤u := by
    have z := Array.before m r k s bound lt
    unfold u check
    omega
  have h := d.after (u-instant m k s)
  have e : address m n k s i+↑(u-instant m k s:Nat)=site m n r (-272) := by
    unfold u check at *
    unfold address site slot instant at *
    omega
  rw [e] at h
  constructor
  · simpa only [sample,experiment,if_neg (Nat.not_lt.mpr before),u] using h.1
  intro j hj
  have g := h.2 (site m n r j) (by unfold site;omega)
  simpa only [sample,experiment,if_neg (Nat.not_lt.mpr before),u] using g

theorem repeated (mask : Nat → Bool) (bound : depth s≤m) (lt : k<r)
    (a : Earliest s mask i) :
    let y := sample m n r i (compare m n k s p q mask)
    y (-272)=s[i]'a.1 ∧ (detector.fires y ↔ s[i]'a.1=false) := by
  have h := later m n k r s p q bound lt (difference m n k s (image m n k s p q) mask a)
  have e : experiment (input m n s p q) (image m n k s p q) (instant m k s)=
      run (input m n s p q) := by
    funext t
    rw [experiment]
    split
    · rfl
    rw [image,←run_add,Nat.add_sub_of_le (by omega)]
  rw [e] at h
  let y := sample m n r i (compare m n k s p q mask)
  change Rightmost (copy m n r s p q (read i)) y (-272) at h
  obtain ⟨u,v,_⟩ := observed m n r s p q bound a.1
  have z : y (-272)=s[i]'a.1 := by
    have ne := h.1
    rw [u] at ne
    cases b : s[i]'a.1 <;> rw [b] at ne <;> simp_all only [Bool.not_false,Bool.not_true,
      ne_eq,Bool.true_eq,Bool.false_eq,Bool.not_eq_true,Bool.not_eq_false]
  refine ⟨z,?_⟩
  change detector.fires y ↔ _
  rw [fires]
  constructor
  · intro g
    exact z.symm.trans (g _ (by decide) (by decide))
  intro g j l w
  by_cases b : j= -272
  · rw [b,z,g];rfl
  exact (h.2 _ (by omega)).symm.trans (v _ (by omega) w)

theorem masks (x : Row) (a b : Nat → Bool) (hi : i<s.length)
    (ne : a i≠b i) (prefixEqual : ∀ j<i, a j=b j) :
    Rightmost (patch m n k s x a) (patch m n k s x b) (address m n k s i) := by
  constructor
  · rw [setting _ _ _ _ _ _ hi,setting _ _ _ _ _ _ hi]
    cases x (address m n k s i) <;> simp [ne]
  intro j gt
  by_cases c : ∃ h<s.length, j=address m n k s h
  · obtain ⟨l,hl,rfl⟩ := c
    have w := ordered m n k s l i
    rw [setting _ _ _ _ _ _ hl,setting _ _ _ _ _ _ hl,prefixEqual _ (by omega)]
  have g : ∀ h<s.length, j≠address m n k s h := fun h l e => c ⟨h,l,e⟩
  rw [other _ _ _ _ _ _ _ g,other _ _ _ _ _ _ _ g]

/-- Equality of the later physical readouts forces equality of all
the simultaneous writes. Take r = n to read at the fixed site -272. -/
theorem writable (a b : Nat → Bool) (bound : depth s≤m) (lt : k<r)
    (eq : ∀ i<s.length, sample m n r i (compare m n k s p q a) (-272)=
      sample m n r i (compare m n k s p q b) (-272)) :
    ∀ i<s.length, a i=b i := by
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : a i=b i
    · exact e
    have w := masks m n k s (image m n k s p q) a b hi e
      (fun j l => ih j l (by omega))
    exact False.elim ((later m n k r s p q bound lt w).1 (eq i hi))

end Rule30.Quad.Command.BobbinStation.Bank.Array
