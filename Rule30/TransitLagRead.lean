import Rule30.TransitLagPhysical
import Rule30.CaptureWide

/-!
Two physical applications of the lag basis. The XOR is in the readout.
The source trajectories and all their individual updates run under
Rule 30, without a supplied control at any later time.
-/
namespace Rule30.Transit.Lag
open Ruler.Tapped.Flow (Bits Digital word)
open Instruction (beat current)
open Front (Rays)

def changes (u : Time.Line) : Time.Line := fun k => u k ^^ u (k+1)

theorem receiver {x : Row} {r : Nat → Int} (q : Rays x 1 r) (n : Nat)
    (h : List Bool → Bool) :
    ∃ mask, mask.length=2^n ∧ ∀ k,
      read mask (changes (fun t => (current x (r n-2) t).shear)) k =
        h (word (fun j => beat x k (r j)) n) := by
  have a := digital q 0 0 (fun _ => false)
  have b := digital q 0 0 (fun _ => true)
  obtain ⟨len,result,_⟩ := basis a b n h
  refine ⟨_,len,fun k => ?_⟩
  have f : bank x 1 r 0 0 (fun _ => false) = fun k j => beat x k (r j) := by
    funext t j; simp [bank]
  have g : Capture.Relation.delta (bank x 1 r 0 0 (fun _ => true)) n =
      changes (fun t => (current x (r n-2) t).shear) := by
    funext t;simp [Capture.Relation.delta,bank,changes]
  rw [← g,result,stream,f]

theorem read_shift (w : List Bool) (u : Time.Line) (k t : Nat) :
    read w (fun j => u (k+j)) t = read w u (k+t) := by
  induction w generalizing t with
  | nil => rfl
  | cons b w ih => simp [read,ih,Nat.add_assoc]

/-- The same wide-capture job, any predicate, all continuously generated
tuples. Only the observer's fixed mask depends on the predicate. -/
theorem capture (z : Capture.Wide.Job) (h : List Bool → Bool) :
    let w := weights z.candidates z.raw z.width h
    w.length=2^z.width ∧ ∀ t, read w (changes z.register) t = h (z.tuple t) := by
  have p : Digital z.candidates := Capture.Scan.digital _ _ _
  have q : Digital z.raw := Ruler.Tapped.Flow.changing _ _
  have e : changes z.register = fun k => Capture.Relation.delta z.raw z.width (z.start+k) := by
    funext t
    simp [changes,z.value,Capture.Relation.delta,Nat.add_assoc]
  obtain ⟨len,result,_⟩ := basis p q z.width h
  exact ⟨len,fun t => by rw [e,read_shift,result,z.computed];rfl⟩

end Rule30.Transit.Lag
