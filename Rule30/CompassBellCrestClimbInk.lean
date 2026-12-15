import Rule30.CompassBellCrestClimbClock

/-!
Every occupied slot carries its actual phase and the signed
rank of all earlier letters. Empty padding carries no key.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
open Plan (Target Slot erase)
open Aligned (colours)

abbrev Key := Option ((target.Phase × Int) × Bool)
def strip (z : Key) : Slot := z.map Prod.snd

def ink (delta : Phase → Int) : target.Phase → Int → List Slot → List Key
  | _,_,[] => []
  | q,r,none::u => none :: ink delta q r u
  | q,r,some b::u =>
    some ((q,r),b) :: ink delta (target.inc q) (if b then r+delta q else r) u

def tagged (delta : Phase → Int) (s : target.Frame) := ink delta s.q 0 s.cells

variable (delta : Phase → Int)

theorem erased (q : target.Phase) (r : Int) (u : List Slot) :
    (ink delta q r u).map strip=u := by
  induction u generalizing q r with
  | nil => rfl
  | cons b u ih => cases b <;> rw [ink,List.map_cons,ih] <;> rfl

theorem inkLength (q : target.Phase) (r : Int) (u : List Slot) :
    (ink delta q r u).length=u.length := by
  rw [←List.length_map (f:=strip),erased]

theorem inkAppend (q : target.Phase) (r : Int) (u v : List Slot) :
    ink delta q r (u++v)=ink delta q r u ++
      ink delta (Aligned.shift target q (erase u).length) (r+rank delta q (erase u)) v := by
  induction u generalizing q r with
  | nil =>
    simp only [List.nil_append,ink,show erase []=[] from rfl,
      List.length_nil,show rank delta q []=0 from rfl,Int.add_zero,
      Aligned.still target q 0 (Nat.zero_mod _)]
  | cons b u ih =>
    cases b with
    | none => rw [List.cons_append,ink,ink,ih];rfl
    | some b =>
      rw [List.cons_append,ink,ink,ih,
        show erase (some b::u)=b::erase u from rfl,List.length_cons,Aligned.increment]
      cases b with
      | false => rfl
      | true =>
        rw [show rank delta q (true::erase u)=delta q+rank delta (target.inc q) (erase u) from rfl,
          ←Int.add_assoc]
        rfl

theorem gaps (q : target.Phase) (r : Int) (m : Nat) :
    ink delta q r (List.replicate m none)=List.replicate m none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,ink,ih,List.replicate_succ]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
