import Rule30.PentaSlantSlot

/-! A single slot can be substituted in flight. This is a diagnostic
on two complete orbits of the same size. The normal execution uses
neither activation nor a replacement. -/
namespace Rule30.Penta.Slant
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Balance
set_option Elab.async false

variable (k : Nat) (u : Word) (b c : Bool) (v : Word)

theorem outside (i : Int) (z : i<laneAt k u v ∨ laneAt k u v+8226≤i) :
    slot k u b v i=slot k u c v i := by
  have s (d : Bool) : slot k u d v i=if i<laneAt k u v+8280 ∧ laneAt k u v≤i then
      (Pace.body Pace.Piece.short 0).testBit ((i-laneAt k u v).toNat-8226)
    else slot k u false v i := by
    have h := Balance.replace k u v d i
    dsimp only at h
    rw [List.length_append,List.length_cons,show u.length+(v.length+1)=u.length+1+v.length by omega,
      ←laneAt] at h
    rw [slot,h]
    split
    · rename_i g
      rw [if_pos (by omega),Balance.block,Slant.split,image,
        Nat.testBit_two_pow_mul_add _ (HiddenTile.Balance.small _ _),(measure d).1,if_neg (by omega)]
    rw [if_neg (by omega)];rfl
  exact (s b).trans (s c).symm

theorem shelter (t : Nat) (l : t<crossing u+48) (i : Int) (e : i<laneAt k u v+2) :
    Ruler.frame (slot k u b v) t i=Ruler.frame (slot k u c v) t i := by
  induction t generalizing i with
  | zero =>
    by_cases g : i<laneAt k u v
    · rw [Ruler.origin,Ruler.origin];exact outside _ _ _ _ _ _ (Or.inl g)
    rw [show i=laneAt k u v+↑(i-laneAt k u v).toNat by omega,
      quiet k u b v _ l _ (by omega),quiet k u c v _ l _ (by omega)]
  | succ t ih =>
    by_cases g : i<laneAt k u v
    · rw [advance,advance,ih (by omega) _ (by omega),ih (by omega) _ (by omega),
        ih (by omega) _ (by omega)]
    rw [show i=laneAt k u v+↑(i-laneAt k u v).toNat by omega,
      quiet k u b v _ l _ (by omega),quiet k u c v _ l _ (by omega)]

def replace (x : Row) (j : Int) (c : Bool) (t : Nat) : Row :=
  fun i => if j≤i ∧ i<j+8226 then (plate c t).testBit (i-j).toNat else x i

theorem substitute (t : Nat) (l : t<crossing u+48) :
    replace (run (slot k u b v) t) (site k u v t) c t=run (slot k u c v) t := by
  funext i
  rw [replace]
  split
  · rename_i g
    have h := sample k u c v t l (i-site k u v t).toNat (by omega)
    rw [show site k u v t+↑(i-site k u v t).toNat=i by omega] at h
    exact h.symm
  rename_i g
  have z (x : Row) : run x t i=Ruler.frame x t (i-↑t) := by rw [Ruler.frame,Int.sub_add_cancel]
  rw [z,z]
  unfold site at g
  by_cases d : i-↑t<laneAt k u v
  · exact shelter _ _ _ _ _ _ l _ (by omega)
  exact Ruler.same (a:=laneAt k u v+8226) (fun j e => outside _ _ _ _ _ j (.inr e)) _ _ (by omega)

theorem late : crossing u+48 < HiddenTile.Balance.arrival (u++b::v) := by
  rw [crossing,HiddenTile.Balance.arrival,List.length_append,List.count_append,List.length_cons];omega

def repaired (k : Nat) (u : Word) (b c : Bool) (v : Word) (t s : Nat) :=
  if s<t then run (slot k u b v) s
  else run (replace (run (slot k u b v) t) (site k u v t) c t) (s-t)

theorem verdict (t : Nat) (l : t<crossing u+48) :
    (∃s,detector.fires (repaired k u b c v t s)) ↔ (u++c::v).count true<k := by
  have e (s : Nat) (h : t≤s) : repaired k u b c v t s=run (slot k u c v) s := by
    rw [repaired,if_neg (by omega),substitute _ _ _ _ _ t l,←run_add,Nat.add_sub_of_le h]
  constructor
  · rintro ⟨s,a⟩
    by_cases h : s<t
    · rw [repaired,if_pos h] at a
      have r := (correct k (u++b::v)).mp ⟨s,a⟩
      exact False.elim (HiddenTile.Balance.first r (Nat.lt_trans (Nat.lt_trans h l) (late u b v)) a)
    rw [e s (by omega)] at a
    exact (correct k _).mp ⟨s,a⟩
  intro h
  refine ⟨HiddenTile.Balance.arrival (u++c::v),?_⟩
  rw [e _ (Nat.le_of_lt (Nat.lt_trans l (late u c v)))]
  exact (earliest h).1

end Rule30.Penta.Slant
