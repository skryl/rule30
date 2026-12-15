import Rule30.CompassBellCrestPotentialPass

/-!
Mark every occupied cell with its own phase and its write start,
including cells holding a zero. Empty padding keeps no label.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential
open Plan (Target Slot erase)
open Aligned (colours after)

abbrev SlotKey (p : Target) := Option (Edge p × Bool)
def strip {p : Target} (z : SlotKey p) : Slot := z.map Prod.snd

namespace Law
variable {p : Target} (a : Law p)

def ink : p.Phase → p.Phase → List Slot → List (SlotKey p)
  | _,_,[] => []
  | q,r,none::u => none :: ink q r u
  | q,r,some b::u =>
    some ((q,r),b) :: ink (p.inc q) (if b then Aligned.shift p r (a.weight q) else r) u

def tagged (s : p.Frame) := a.ink s.q (after p s) s.cells

theorem erased (q r : p.Phase) (u : List Slot) :
    (a.ink q r u).map strip=u := by
  induction u generalizing q r with
  | nil => rfl
  | cons b u ih => cases b <;> rw [ink,List.map_cons,ih] <;> rfl

theorem inkLength (q r : p.Phase) (u : List Slot) :
    (a.ink q r u).length=u.length := by
  rw [←List.length_map (f:=strip),erased]

theorem inkAppend (q r : p.Phase) (u v : List Slot) :
    a.ink q r (u++v)=a.ink q r u ++
      a.ink (Aligned.shift p q (erase u).length)
        (Aligned.shift p r (charge a.weight (colours p q (erase u)))) v := by
  induction u generalizing q r with
  | nil =>
    simp only [List.nil_append,ink,show erase []=[] from rfl,colours,
      List.length_nil,show charge a.weight []=0 from rfl,
      Aligned.still p r 0 (Nat.zero_mod _),Aligned.still p q 0 (Nat.zero_mod _)]
  | cons b u ih =>
    cases b with
    | none => rw [List.cons_append,ink,ink,ih];rfl
    | some b =>
      rw [List.cons_append,ink,ink,ih,
        show erase (some b::u)=b::erase u from rfl,List.length_cons,Aligned.increment,colours]
      cases b with
      | false => rfl
      | true =>
        simp only [if_true,show ∀ u,charge a.weight (q::u)=a.weight q+charge a.weight u
          from fun _ => rfl,add,List.cons_append]

theorem gaps (q r : p.Phase) (m : Nat) :
    a.ink q r (List.replicate m none)=List.replicate m none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,ink,ih,List.replicate_succ]

end Law
end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential
