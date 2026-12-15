import Rule30.TwoDuplexSignEdit
import Rule30.TwoFeedbackInput

/-!
A uniform finite input with one 101-site left period and a blank
right tail. Its width grows logarithmically in each operand. The
physical decoder gives both instructions' combined return on the
same row as the stationary alarm.
-/
namespace Rule30.Two.Duplex.Signed
open Rotor.Front.Pair.Compass
open DoubleTape.Direction.Cascade.Alarm

def width (x : Nat) := x.log2/2+1
def amount (x y : Nat) := stages (width x) (width y)

theorem fits (x : Nat) : x<4^width x := by
  rw [show (4:Nat)=2^2 by decide,← Nat.pow_mul]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right
    (by decide : 0<(2:Nat)) (by unfold width;omega))

theorem debit (x : Nat) : space false (width x) x := fits x

theorem direction (y : Nat) : room (width y) y := by
  have h := fits y
  by_cases g : y%2=1 <;> simp [room,space,odd,g] <;> omega

def left : Period := ⟨List.ofFn (fun i : Fin 101 => bit (54-i.val)),by rw [List.length_ofFn];decide⟩
def startAt (n : Nat) : Int := -40-11*finish n
def span (n : Nat) := 242+12*finish n

theorem left.read (n : Nat) (i : Int) (l : i<startAt n) :
    left.read (startAt n-i-1).toNat=stock 0 i := by
  simp only [left,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,stock]
  apply bit.same
  unfold startAt finish blocks at *
  omega

def depth (w : List Bool) := amount (w.count true) (w.count false)
def row (p : Policy) (w : List Bool) :=
  watch p (width (w.count true)) (width (w.count false)) (w.count true) (w.count false) true

def encoder (p : Policy) :=
  Feedback.patch left (fun w => startAt (depth w)) (fun w => span (depth w)) (row p)

def args (x y : Nat) := List.replicate x true ++ List.replicate y false

theorem encoded (p : Policy) (w : List Bool) : (encoder p).row w=row p w := by
  apply Feedback.patched
  · intro i l
    rw [left.read _ _ l]
    exact ((patch _ _ _ _ _ _ _).1 (by unfold cut;unfold startAt depth amount at l;omega)).symm
  intro i h
  apply (patch _ _ _ _ _ _ _).2
  unfold startAt span depth amount at h
  unfold origin
  omega

theorem launch (p : Policy) (x y : Nat) :
    (encoder p).row (args x y)=watch p (width x) (width y) x y true := by
  rw [encoded]
  simp [row,args,List.count_replicate]

theorem size_bound (p : Policy) (x y : Nat) :
    ((encoder p).data (args x y)).length≤10034+1344*amount x y := by
  simp only [encoder,Feedback.patch,List.length_ofFn,depth,args,List.count_append,
    List.count_replicate,span]
  have h := (finish.bound (amount x y)).2
  simp
  omega

theorem machine {Q : Type} (p : Q → Instr Q) (entry : Q) (op paid empty : Bool → Q)
    (policy : Policy) (first : p entry=.decX (op false) (op true))
    (second : ∀ b, p (op b)=operation (policy b) (paid b) (empty b)) (x y : Nat) :
    let r := (encoder policy).row (args x y)
    let j := origin (amount x y)
    decode paid empty r j (width x) (width y)=
      iterateSource (Two.step p) (⟨entry,x,y⟩ : Config Q) 2 ∧
    (detector.eventually r ↔ policy (decide (x=0))=false ∧ y=0) := by
  rw [launch]
  obtain ⟨_,_,d,f⟩ := runs policy (debit x) (direction y) true
  exact ⟨law p _ entry op paid empty policy first second _ d f,
    detected policy (debit x) (direction y) true⟩

end Rule30.Two.Duplex.Signed
