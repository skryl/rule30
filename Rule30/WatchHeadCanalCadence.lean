import Rule30.WatchHeadCanalTripleEarly
import Rule30.WatchHeadCanalAgeRun
import Rule30.WatchHeadCanalTwice

/-! The word 0010000 reproduces at phase six, passing a marked
phase test on every lap without enabling it. A different leading
digit can enter the very same phase on the next generation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cadence
open Compass.Pulse (Word)

def ring : Word := [false,false,true,false,false,false,false]

def prog : CTS.Program :=
  ⟨7,by decide,fun i => match i.val with
    | 0 => [true,false] | 1 => ring | 2 => [true]
    | 6 => List.replicate 17 false | _ => []⟩

def goal : Plan.Target :=
  ⟨prog,⟨6,by decide⟩,17,by decide,by
    intro i
    change (match i.val with
      | 0 => [true,false] | 1 => ring | 2 => [true]
      | 6 => List.replicate 17 false | _ => []).length≤17
    split <;> decide⟩

def lap : Nat → Word
  | 0 => []
  | k+1 => ring++lap k

def tape (k : Nat) (a b c : Bool) : Word := [a,b,c,false,false,false]++lap k
def size (k : Nat) := 6+7*k
def initial := CTS.initial prog
def visit (w : Word) : CTS.Config prog := ⟨goal.mark,w⟩
def feed (a b c : Bool) : Word :=
  (if a then [true,false] else []) ++ (if b then ring else []) ++ (if c then [true] else [])
def grow (s : CTS.Config prog) := s.tape.head?=some true ∧ prog.rules s.phase≠[]
instance (s : CTS.Config prog) : Decidable (grow s) := by unfold grow;infer_instance

def tally (s : CTS.Config prog) : Nat → Nat
  | 0 => 0
  | k+1 => (if grow s then 1 else 0)+tally (CTS.next s) k

def quiet (s : CTS.Config prog) : Nat → Bool
  | 0 => true
  | k+1 => !s.tape.isEmpty && !(s.phase==goal.mark && s.tape.head?==some true) &&
      quiet (CTS.next s) k

def Span (s : CTS.Config prog) (k : Nat) (v : CTS.Config prog) (r : Nat) :=
  iterateSource CTS.next s k=v ∧ quiet s k=true ∧ tally s k=r

theorem join {x y z : CTS.Config prog} {a b u v : Nat}
    (h : Span x a y u) (e : Span y b z v) : Span x (a+b) z (u+v) := by
  refine ⟨by rw [Latch.Scan.add,h.1,e.1],?_,?_⟩
  · have t (w : CTS.Config prog) (r : Nat) :
        quiet w (r+b)=(quiet w r && quiet (iterateSource CTS.next w r) b) := by
      induction r generalizing w with
      | zero => simp [quiet,iterateSource]
      | succ r ih => rw [Nat.succ_add,quiet,ih,quiet,iterateSource];simp only [Bool.and_assoc]
    rw [t,h.1,h.2.1,e.2.1];rfl
  have t (w : CTS.Config prog) (r : Nat) :
      tally w (r+b)=tally w r+tally (iterateSource CTS.next w r) b := by
    induction r generalizing w with
    | zero => simp [tally,iterateSource]
    | succ r ih => rw [Nat.succ_add,tally,ih,tally,iterateSource,Nat.add_assoc]
  rw [t,h.1,h.2.2,e.2.2]

theorem passing {s : CTS.Config prog} {i k : Nat} (h : quiet s k=true) (hi : i<k) :
    ¬CTS.halted (iterateSource CTS.next s i) ∧ ¬goal.marked (iterateSource CTS.next s i) := by
  induction k generalizing s i with
  | zero => omega
  | succ k ih =>
    simp only [quiet,Bool.and_eq_true,Bool.not_eq_true',Bool.and_eq_false_imp,
      beq_iff_eq] at h
    cases i with
    | zero =>
      rw [iterateSource]
      exact ⟨fun q => by have e := h.1.1;rw [show s.tape=[] from q] at e;contradiction,
        fun q => by have e := h.1.2;simp [q.1,q.2] at e⟩
    | succ i => exact ih (s:=CTS.next s) h.2 (by omega : i<k)

theorem rotates (v : Word) : Span (visit (ring++v)) 7 (visit (v++ring)) 1 := by
  simp [Span,visit,ring,iterateSource,quiet,tally,grow,CTS.next,goal,prog]
  exact ⟨rfl,fun h => (by decide : (1:Nat)≠6) (congrArg Fin.val h)⟩

set_option maxHeartbeats 2000000 in
theorem start (a b c : Bool) (v : Word) :
    Span (initial ([a,b,c,false,false,false]++v)) 6 (visit (v++feed a b c))
      (a.toNat+b.toNat+c.toNat) := by
  cases a <;> cases b <;> cases c <;>
    simp [Span,initial,CTS.initial,feed,visit,iterateSource,quiet,tally,grow,CTS.next,goal,prog,
      List.append_assoc,ring] <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cadence
