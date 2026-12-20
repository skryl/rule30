import Rule30.BobbinLogicTailBoundaryPulsePostRecord

/-! Search an arbitrary number of conjunctions on one orbit.
The nearest match is indexed from the western end. Its time
certificate is independent of the remaining records. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Request

abbrev Data := Nat → Op
def area (f : Data) : Nat → Tape → Tape
  | 0, s => s
  | m+1, s => record (f m) (area f m s)

def Unmatched (f : Data) (m : Nat) := ∀j,j<m → hit (f j)=false
def Found (f : Data) (j : Nat) := Unmatched f j ∧ hit (f j)=true
def amount (j : Nat) := 54+56*j

variable {x s : Tape} {n m j i : Nat} {o : Op} {f : Data}

theorem eight (hn : 2≤n) (q : Distance x n 8) (d : drop x n=record o s) :
    Distance x (n+976) 8 := by
  cases p : hit o with
  | false => exact idle p q d
  | true => exact (Distance.split (i:=8) (j:=46) (launch hn p q d).pulses).1

theorem transparent (d : drop x n=area f m s)
    (g : Unmatched f m) (q : Distance x n i) : Distance x (n+976*m) i := by
  induction m generalizing n with
  | zero => exact q
  | succ m ih =>
    rw [area] at d
    rw [show n+976*(m+1)=n+976+976*m by omega]
    exact ih (exit d) (fun j l => g j (by omega)) (idle (g m (by omega)) q d)

theorem onward (hn : 2≤n) (d : drop x n=area f m s)
    (g : Unmatched f m) (q : Message x n i) :
    Message x (n+976*m) (i+56*m) := by
  induction m generalizing n i with
  | zero => exact q
  | succ m ih =>
    rw [area] at d
    rw [show n+976*(m+1)=n+976+976*m by omega,show i+56*(m+1)=i+56+56*m by omega]
    exact ih (by omega) (exit d) (fun j l => g j (by omega)) (advance hn (g m (by omega)) q d)

theorem select (hn : 2≤n) (d : drop x n=area f m s)
    (g : Found f j) (l : j<m) (q : Distance x n 8) :
    Message x (n+976*m) (amount j) := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [area] at d
    rw [show n+976*(m+1)=n+976+976*m by omega]
    by_cases e : j=m
    · subst m
      exact onward (by omega) (exit d) g.1 (launch hn g.2 q d)
    exact ih (by omega) (exit d) (by omega) (eight hn q d)

def pad (m : Nat) := List.replicate ((6+6*m)%10) false
def seed (f : Data) (m : Nat) := prefixTape (pad m) (area f m stock)
def span (m : Nat) := Field.width (pad m)+976*m

theorem enter (q : Distance x n i) (d : drop x n=seed f m) :
    Distance x (n+Field.width (pad m)) i ∧
    drop x (n+Field.width (pad m))=area f m stock := by
  have t := Repeat.before x n (12*i)
  rw [show trace _ _ _=_ from q,d,seed] at t
  exact ⟨Field.across q (t.trans (shiftStock _ _ _)),endStock d⟩

theorem size (m : Nat) : Field.width (pad m)=14*((6+6*m)%10) := by
  have h (k : Nat) : Field.width (List.replicate k false)=14*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,Field.width,ih,show extent false=14 by rfl]
      omega
  exact h _

theorem positive (m : Nat) : 2≤span m := by
  rw [span,size]
  by_cases e : m=0
  · subst m; decide
  omega

theorem found (g : Found f j) (l : j<m) :
    Reset.Stored (Toggle.board (seed f m)) (span m) (amount j) := by
  let i := 10+amount j
  obtain ⟨a,d⟩ := Field.Machine.Fixed.start i false (seed f m)
  obtain ⟨h,b⟩ := enter a.pulses d
  rw [show 3*i=8+(3*i-8) by unfold i;omega] at h
  have q := select (by omega) b g l h.split.1
  have e := installed (seed f m)
  refine Toggle.expose e.1 a.pulses (d.trans e.2.symm) ?_ (positive m) ?_
  · rw [span,←Nat.add_assoc];exact q.trace
  rw [List.length_append,List.length_reverse,stack,train_size,show fence.length=26 by rfl]
  unfold i; omega

theorem clearTrace (g : Unmatched f m) (k : Nat) :
    Shows (Toggle.board (seed f m)) (span m) (stack k).reverse := by
  obtain ⟨a,d⟩ := Field.Machine.Fixed.start k false (seed f m)
  obtain ⟨h,b⟩ := enter a.pulses d
  rw [show 3*k=k+(2*k) by omega] at h
  have q := transparent b g h.split.1
  have e := installed (seed f m)
  refine Toggle.expose e.1 a.pulses (d.trans e.2.symm) ?_ (positive m) ?_
  · rw [span,←Nat.add_assoc];exact q.future
  rw [List.length_reverse,stack,train_size];omega

end Request
end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
