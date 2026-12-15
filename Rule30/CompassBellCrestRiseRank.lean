import Rule30.CompassBellCrestRiseLate

/-!
For the passive slot reader, store the signed prefix weight
instead of any earlier queue. The starting weight of a child
block is floor(5r/2) when the parent's weight is r.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
open Pulse (Word)
open Plan (Target Slot erase pack)
open Aligned (colours)

def delta (q : target.Phase) : Int :=
  match q.val%3 with
  | 0 => 1
  | 1 => -1
  | _ => 0

def rank (q : target.Phase) (w : Word) : Int := ((colours target q w).map delta).sum
def scale (r : Int) := 5*r/2
def lane (r : Int) := phase (decide (r%2=1))
def Good (q : target.Phase) (r : Int) := q.val/3=(r%2).toNat
def ReadyWord : target.Phase → Int → Word → Prop
  | _,_,[] => True
  | q,r,false::w => ReadyWord (target.inc q) r w
  | q,r,true::w => Good q r ∧ ReadyWord (target.inc q) (r+delta q) w

theorem starts (p : Bool) (w : Word) (r : Int) (h : r%2=p.toNat) :
    ReadyWord (phase p) r (seed w) := by
  induction w generalizing p r with
  | nil =>
    cases p <;> simp [seed,body,last,ReadyWord,Good,phase,target,Target.inc] at * <;> omega
  | cons b w ih =>
    rw [show seed (b::w)=token b++seed w from List.append_assoc ..]
    specialize ih (!p) (r+(if b then 1 else -1)) (by cases p <;> cases b <;> simp at * <;> omega)
    cases p <;> cases b <;>
      simp [token,ReadyWord,Good,phase,target,Target.inc,delta] at * <;> exact ⟨by omega,ih⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
