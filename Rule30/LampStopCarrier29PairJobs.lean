import Rule30.LampStopCarrier29PairRun

/-! Physically reused low bit, arbitrary tally and any concatenation of fresh weighted inputs. -/
namespace Rule30.LampStop.Carrier29.Pair
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

structure Job where
  bit : Bool
  weight : Nat
  deriving Repr,DecidableEq

def Job.code (a : Job) : List Op := .load a.bit :: (List.replicate a.weight .use ++ [.release])
def Job.span (a : Job) := 527+481*a.weight
def Job.delay (a : Job) := 374+344*a.weight
def Job.shift (a : Job) := 3+4*a.weight
def Job.gain (a : Job) := a.weight*a.bit.toNat

def slots : List Job → List Op
  | [] => []
  | a::v => a.code ++ slots v

def total (f : Job → Nat) : List Job → Nat
  | [] => 0
  | a::v => f a+total f v

def gain := total Job.gain
def span := total Job.span
def shift := total Job.shift
def delay := total Job.delay

variable {x : Row} {n p t : Nat} {b : Bool} {v : List Op} {a : Job}

theorem loop (r : Nat) (h : Signal x n p t (some b)) (l : 2≤n)
    (d : Stack x n p (List.replicate r .use ++ v)) :
    Signal x (n+481*r) (p+4*r) (t+344*r+29*(r*b.toNat)) (some b) ∧
    Stack x (n+481*r) (p+4*r) v := by
  induction r generalizing n p t with
  | zero => simpa using And.intro h d
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append] at d
    obtain ⟨s,f⟩ := d
    rw [show n+481*(r+1)=n+481+481*r by omega,show p+4*(r+1)=p+4+4*r by omega,
        Nat.succ_mul r b.toNat,show t+344*(r+1)+29*(r*b.toNat+b.toNat)=
          t+(344+29*b.toNat)+344*r+29*(r*b.toNat) by omega]
    exact ih (useBit h l s) (by omega) f

theorem replicate (m n : Nat) : List.replicate (m+n) Op.use=List.replicate m .use++List.replicate n .use := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

theorem at_use (r : Nat) (h : Arrival x n p t) (l : 2≤n)
    (d : Stack x n p (a.code++v)) (le : r≤a.weight) :
    Signal x (n+328+481*r) (p+2+4*r) (t+230+344*r+29*(r*a.bit.toNat)) (some a.bit) := by
  rw [Job.code,List.cons_append,List.append_assoc] at d
  obtain ⟨s,f⟩ := d
  rw [←Nat.add_sub_of_le le,replicate,List.append_assoc] at f
  exact (loop r (load h l s) (by omega) f).1

theorem job (h : Arrival x n p t) (l : 2≤n) (d : Stack x n p (a.code++v)) :
    Arrival x (n+a.span) (p+a.shift) (t+a.delay+29*a.gain) ∧
    Stack x (n+a.span) (p+a.shift) v := by
  rw [Job.code,List.cons_append,List.append_assoc] at d
  obtain ⟨s,f⟩ := d
  obtain ⟨u,g,z⟩ := loop a.weight (load h l s) (by omega) f
  unfold Job.span Job.shift Job.delay Job.gain
  rw [show n+(527+481*a.weight)=n+328+481*a.weight+199 by omega,
    show p+(3+4*a.weight)=p+2+4*a.weight+1 by omega,
    show t+(374+344*a.weight)+29*(a.weight*a.bit.toNat)=
      t+230+344*a.weight+29*(a.weight*a.bit.toNat)+144 by omega]
  exact ⟨release u (by omega) g,z⟩

theorem execute (u : List Job) (h : Arrival x n p t) (l : 2≤n)
    (d : Stack x n p (slots u++v)) :
    Arrival x (n+span u) (p+shift u) (t+delay u+29*gain u) ∧ Stack x (n+span u) (p+shift u) v := by
  induction u generalizing n p t with
  | nil => simpa [span,shift,delay,gain,total] using And.intro h d
  | cons a u ih =>
    rw [slots,List.append_assoc] at d
    obtain ⟨s,q⟩ := job h l d
    have g := ih s (by omega) q
    unfold span shift delay gain at *
    rw [total,total,total,total,←Nat.add_assoc,←Nat.add_assoc p,show
      t+(a.delay+total Job.delay u)+29*(a.gain+total Job.gain u)=
        t+a.delay+29*a.gain+total Job.delay u+29*total Job.gain u by omega]
    exact g

end Rule30.LampStop.Carrier29.Pair
