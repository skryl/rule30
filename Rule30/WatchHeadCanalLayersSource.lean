import Rule30.WatchHeadCanalLayers

/-! One ordinary generation consumes the entire expansion and
restores the input. Every intervening phase-zero read is low. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity.Layers
open Compass.Pulse (Word)

theorem block (a : Bool) (w : Word) :
    Span (initial (letter a++w)) 4 (initial (w++[a])) 1 := by
  refine ⟨?_,?_,?_⟩
  · cases a <;> simp [letter,iterateSource,initial,CTS.initial,CTS.next,prog] <;> decide
  · intro i h
    have k : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases k with rfl|rfl|rfl|rfl <;> cases a <;>
      simp [letter,iterateSource,initial,CTS.initial,CTS.next,prog,goal,Plan.Target.marked]
  cases a <;> simp [letter,tally,initial,CTS.initial,CTS.next,prog]

theorem generation (w v : Word) :
    Span (initial (expand w++v)) (expand w).length (initial (v++w)) w.length := by
  induction w generalizing v with
  | nil => simp [Span,expand,iterateSource,tally]
  | cons a w ih =>
    have q := block a (expand w++v)
    rw [List.append_assoc] at q
    have r := join q (ih (v++[a]))
    rw [List.append_assoc v,show 1+w.length=(a::w).length by simp;omega] at r
    rw [expand,List.length_append,List.append_assoc]
    exact r

def weight (d : Nat) (w : Word) := ((stack d w).length-w.length)/3

theorem accounting (d : Nat) (w : Word) :
    (stack d w).length=3*weight d w+w.length ∧ d*w.length≤weight d w := by
  induction d with
  | zero => simp [weight,stack]
  | succ d ih =>
    have q : weight (d+1) w=(stack d w).length+weight d w := by
      rw [weight,stack,large]; omega
    rw [q,stack,large,Nat.succ_mul d]
    omega

theorem peel (d : Nat) (w : Word) :
    Span (initial (stack d w)) (4*weight d w) (initial w) (weight d w) := by
  induction d with
  | zero => simp [weight,stack,Span,iterateSource,tally]
  | succ d ih =>
    have e := (accounting d w).1
    have q : weight (d+1) w=(stack d w).length+weight d w := by
      rw [weight,stack,large]; omega
    have g := generation (stack d w) []
    rw [List.append_nil,List.nil_append,large] at g
    rw [q,stack,Nat.mul_add]
    exact join g ih

def prior (w : Word) := 4*((w.length-(read w).length)/3)
def count (w : Word) := prior w+Scan.count prog (read w)

theorem layers (d : Nat) (w : Word) :
    prior (stack d (tape w))=4*weight d (tape w) := by rw [prior,recover];rfl

theorem countSource (d : Nat) (w : Word) :
    count (stack d (tape w))=4*weight d (tape w)+Scan.count prog (tape w) := by
  rw [count,layers,recover]

theorem history (d : Nat) (w : Word) :
    Span (initial (stack d (tape w))) (count (stack d (tape w)))
      (stop (parity w)) (weight d (tape w)+(writes w+1)) := by
  rw [countSource]
  exact join (peel d _) (Parity.history w)

theorem before (d : Nat) (w : Word) :
    Span (initial (stack d (tape w))) (count (stack d (tape w))-1)
      (last w) (weight d (tape w)+writes w) := by
  rw [countSource,Parity.count,
    show 4*weight d (tape w)+((tape w).length+(zeros w+1))-1=
      4*weight d (tape w)+((tape w).length+zeros w) by omega]
  exact join (peel d _) (atLast w)

theorem long (d : Nat) (w : Word) :
    4*(d*(tape w).length)+(12*w.length+6)≤count (stack d (tape w)) ∧
    d*(tape w).length+(3*w.length+2)≤weight d (tape w)+writes w := by
  have q := Parity.long w
  have e := (accounting d (tape w)).2
  rw [countSource]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity.Layers
