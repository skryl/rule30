import Rule30.ForwardLoomStrikeBad

/-! Isolation on the whole raw parser, with no address or
phase alignment hypothesis on the proposed parse. -/
namespace Rule30.SparseTag.Strike
open Rotor.Front.Pair.Compass.Queue (launch formula aligned)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Offset (raw chosen)
open Rotor.Front.Pair.Compass.Queue.Flare

theorem mismatched {x y : Line} {c : Clock} {t j : Nat} {z : Bits}
    (l : (inputs x).length=(inputs y).length) (e : inputs x≠inputs y)
    (g : c.E=launch 0 (inputs x)) (a : launch 0 (inputs y)+t=launch (3*j) z)
    (b : (inputs x).length≤j) (i : Nat) (s : Bool) (v : Bits) :
    c.parse (c.row t) i (s::v)=false := by
  rw [Lift.widthIn,Lift.widthIn] at l
  rw [Lift.widthIn] at b
  obtain ⟨k,h,u⟩ := distinct x y (by omega) (fun r => e (congrArg inputs r))
  have d : 2^(k+6) ∣ launch 0 (inputs y)+t := by
    rw [a]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : k+6≤3*j)) (aligned _ _)
  apply Bad.excludes (k:=k)
  rw [g]
  apply bad d
  simp only [formula,Nat.pow_zero,Nat.one_mul]
  rcases u with f|f
  · exact .inl ((f.add 1).add t)
  exact .inr ((f.add 1).add t)

variable (d m n : Nat) (b : Bool)

theorem isolation (i : Nat) (s : Bool) (v : Bits) :
    let c := clock d m n b
    let l := m+n
    c.parse (c.row (age d l)) i (s::v)=true ↔
      (chosen m n ∧ m+b.toNat≠n+1) ∧ i=3*index d l ∧ s::v=line l := by
  dsimp only
  rw [←identity d m n b]
  by_cases h : raw d m n b=reference d (m+n)
  · have e := arrival d (m+n)
    rw [←h] at e
    rw [(clock d m n b).parsed (n:=age d (m+n)) e, and_iff_right h]
  have u : (raw d m n b).length=(reference d (m+n)).length := by rw [length,Offset.length]
  have g : (raw d m n b).length≤index d (m+n) := by rw [u,length];exact (lower ..).1
  have f := mismatched (c:=clock d m n b)
    (x:=Lift.raise d (Select.line (Offset.fields m n) b))
    (y:=Lift.raise d (Select.line (Offset.central (m+n)) (beta (m+n))))
    u h rfl (arrival d (m+n)) g i s v
  exact iff_of_false (by rw [f];decide) (fun t => h t.1)

theorem reports :
    let c := clock d m n b
    c.Mark program.size 3 (c.row (age d (m+n))) ↔ chosen m n ∧ m+b.toNat≠n+1 := by
  constructor
  · rintro ⟨j,v,_,h⟩
    exact ((isolation d m n b j true v).mp h).1
  intro a
  have h := (identity d m n b).mpr a
  have p := (timed d m n b h).2.2.2
  have g := (timed d m n b h).2.1
  have z := (Focus.Path.reaches (p:=program) g.live).1
  exact ⟨3*index d (m+n),[false,false,false]++
      stream (beginLine (beta (m+n))++main (Offset.last (m+n))),
    congrArg Fin.val (z.symm.trans p.1),(isolation d m n b _ _ _).mpr ⟨a,rfl,rfl⟩⟩

end Rule30.SparseTag.Strike
