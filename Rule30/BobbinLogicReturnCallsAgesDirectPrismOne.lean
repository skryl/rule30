import Rule30.BobbinLogicReturnCallsAgesDirectPrismCut

/-! A single emitted high cannot drive both data calls of a returning
middle. This uses the actual initial active phases 4 and 0. No later
phases are fixed and the histories need not have the same length. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism
open Action (act below rep)
open Tail.Pulse (profile)
open Drift (Sends)
open Edge (Ends)
set_option Elab.async false
set_option maxRecDepth 25000

def clash (x m y : Tape) :=
  (Exact.sendFast 0 x).write≠0 ∨ (Exact.sendFast 0 y).write≠0 ∨
    m=[] ∨ m=m.take (m.length-y.length)++y

instance (x m y : Tape) : Decidable (clash x m y) := by unfold clash;infer_instance

def fails : Nat → Tape → Tape → Tape → Bool
  | 0,_,_,_ => false
  | n+1,x,m,y =>
    decide (y≠rep [2] 5) && (decide (clash x m y) || [0,1,2,3,4].all (fun p =>
      let z := Exact.sendFast p m
      fails n (Exact.sendFast p x).ones z.ones (Exact.sendFast z.write y).ones))

def safe (s m y : Tape) :=
  ∀a b,s=a++b → Apart (below m a) (below y (act m a))

variable {x m y s t : Tape} {p q : Digit} {n a : Nat}

theorem safe.next (h : safe (p::s) m y) :
    safe s (send p m).ones (send (send p m).write y).ones := by
  intro a b e
  exact h (p::a) b (by rw [e];rfl)

theorem clear (d : Sends (p::s) x (p::s) unitWord)
    (g : Sends (act m (p::s)) y (act m (p::s)) (rep [2] 5))
    (c : safe (p::s) m y) : ¬clash x m y := by
  have b : Apart m y := c [] _ rfl
  rw [clash,Exact.sendFast.eq,Exact.sendFast.eq]
  rw [act] at g
  rintro (k|k|k|k)
  · exact k (Tail.Pulse.Lock.stable d).1
  · exact k (Tail.Pulse.Lock.stable g).1
  · apply b.2 0
    exact ⟨[],by rw [k];rfl⟩
  exact b.1 ⟨_,k⟩

theorem refute (h : fails n x m y=true) (d : Sends s x s unitWord)
    (g : Sends (act m s) y (act m s) (rep [2] 5)) (c : safe s m y) : False := by
  induction n generalizing s x m y with
  | zero => contradiction
  | succ n ih =>
    rw [fails,Bool.and_eq_true,decide_eq_true_eq] at h
    cases s with
    | nil => exact h.1 g.2
    | cons p s =>
      have w := h.2
      rw [decide_eq_false (clear d g c),Bool.false_or,List.all_eq_true] at w
      have r := w p ((show ∀i : Digit,i∈[0,1,2,3,4] by decide) p)
      simp only [Exact.sendFast.eq] at r
      rw [act] at g
      exact ih r (Tail.Pulse.Lock.stable d).2 (Tail.Pulse.Lock.stable g).2 c.next

def checkFirst (p r i : Digit) :=
  fails 6 (Exact.sendFast p (units 5)).ones (Normal.move p [i])
    (Exact.sendFast (p+r) [2]).ones

set_option maxHeartbeats 12000000 in
theorem rejected : ∀r i : Digit,checkFirst 4 r i=true ∨ checkFirst 0 r i=true := by
  decide +kernel

def Data (p : Digit) (m : Tape) :=
  ∃s q t a,a≤3 ∧ Sends (p::s) (units 5) (p::s) unitWord ∧
    SendsTo (p::s) m (q::t) (m++rep [2] a) ∧
    Sends (q::t) [2] (q::t) (rep [2] 5)

theorem cannot (h : Data p m) {i : Digit} (w : image m=[i]) :
    checkFirst p (root m) i≠true := by
  obtain ⟨s,q,t,a,e,d,f,g⟩ := h
  have u : act (send p m).ones s=t := (List.cons.inj f.1).2
  have b : safe s (send p m).ones (send q [2]).ones := by
    intro l r k
    subst s
    rw [Action.extend] at u
    subst t
    exact standard d f g e (Action.length _ _).symm
  intro z
  rw [checkFirst,Exact.sendFast.eq,Exact.sendFast.eq,firstShift f,←w] at z
  have j : Normal.move p (image m)=(send p m).ones := by rw [translate]
  rw [j] at z
  have v := (Tail.Pulse.Lock.stable g).2
  rw [←u] at v
  exact refute z (Tail.Pulse.Lock.stable d).2 v b

theorem minimum (a : Data 4 m) (b : Data 0 m) : 2≤(image m).length := by
  cases w : image m with
  | nil =>
    obtain ⟨s,q,t,n,_,d,f,g⟩ := a
    have ne := live f (exactPath g) (Tail.Pulse.Lock.needMiddle d g f.1)
    rw [translate,w] at ne
    exact False.elim (ne rfl)
  | cons i r =>
    cases r with
    | nil =>
      cases rejected (root m) i with
      | inl z => exact False.elim (cannot a w z)
      | inr z => exact False.elim (cannot b w z)
    | cons j u => simp

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism
