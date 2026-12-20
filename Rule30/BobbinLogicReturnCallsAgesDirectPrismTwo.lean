import Rule30.BobbinLogicReturnCallsAgesDirectPrismRing

/-! Check all two-high middles. Tests need only a short prefix and
seven phase-four traps. The trapped trajectories are excluded at
every later time by Ring.trapped. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism.Ring
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

def first : Tape := [0,1,2,1,2,4,0,4,1,2,4,4,4,0,4,4,0,1]
def second : Tape := [4,4,0,4,4,0,1,0,1,2,1,2,4,0,4,1,2,4]

def traps : List (Tape × Tape) := [
  (first,[0]),(first,[0,4]),(first,[1]),(first,[4]),
  (second,[1]),(second,[2]),(second,[4])]

def quick (x y : Tape) :=
  ∀k : Fin 15,
    let a := advance k.val (Tail.Pulse.Lock.count x)
    let b := advance k.val (Tail.Pulse.Lock.count y)
    b≠Tail.Pulse.Lock.empty ∧ (forcedFour a b ∨
      (escape a b ∧ short (Tail.Pulse.profile (Tail.Pulse.Lock.row 1 (four k.val x)))))

instance (a : State) : Decidable (short a) := by unfold short;infer_instance
instance (a b : Tail.Pulse.Lock.Counts) : Decidable (forcedFour a b) := by unfold forcedFour;infer_instance
instance (a b : Tail.Pulse.Lock.Counts) : Decidable (escape a b) := by unfold escape;infer_instance
instance (x y : Tape) : Decidable (quick x y) := by unfold quick;infer_instance

theorem counted : ∀z∈traps, (3:Digit)∉z.1 ∧ (3:Digit)∉z.2 ∧ quick z.1 z.2 := by
  decide +kernel

theorem certified : ∀z∈traps, (3:Digit)∉z.1 ∧ (3:Digit)∉z.2 ∧ cycle z.1 z.2 := by
  intro z e
  obtain ⟨h,k,p⟩ := counted z e
  refine ⟨h,k,fun i => ?_⟩
  rw [guard,(clean h _).2,(clean k _).2]
  exact p i

def clash2 (x m y : Tape) := clash x m y ∨
  y=y.take (y.length-m.length)++m ∨ ((3:Digit)∉m ∧ (x,y)∈traps)

instance (x m y : Tape) : Decidable (clash2 x m y) := by unfold clash2;infer_instance

def rejects : Nat → Tape → Tape → Tape → Bool
  | 0,_,_,_ => false
  | n+1,x,m,y =>
    decide (y≠rep [2] 5) && (decide (clash2 x m y) || [0,1,2,3,4].all (fun p =>
      let z := Exact.sendFast p m
      rejects n (Exact.sendFast p x).ones z.ones (Exact.sendFast z.write y).ones))

variable {x m y s t : Tape} {p q : Digit} {n a : Nat}

theorem clear2 (d : Sends (p::s) x (p::s) unitWord)
    (g : Sends (act m (p::s)) y (act m (p::s)) (rep [2] 5))
    (c : safe (p::s) m y) : ¬clash2 x m y := by
  rintro (w|w|⟨e,w⟩)
  · exact clear d g c w
  · have z : Apart m y := c [] _ rfl
    apply z.2 1
    rw [rep,rep,List.append_nil]
    exact ⟨_,w⟩
  obtain ⟨u,v,j⟩ := certified _ w
  exact trapped u v e j d g

theorem refute2 (h : rejects n x m y=true) (d : Sends s x s unitWord)
    (g : Sends (act m s) y (act m s) (rep [2] 5)) (c : safe s m y) : False := by
  induction n generalizing s x m y with
  | zero => contradiction
  | succ n ih =>
    rw [rejects,Bool.and_eq_true,decide_eq_true_eq] at h
    cases s with
    | nil => exact h.1 g.2
    | cons p s =>
      have w := h.2
      rw [decide_eq_false (clear2 d g c),Bool.false_or,List.all_eq_true] at w
      have r := w p ((show ∀i : Digit,i∈[0,1,2,3,4] by decide) p)
      simp only [Exact.sendFast.eq] at r
      rw [act] at g
      exact ih r (Tail.Pulse.Lock.stable d).2 (Tail.Pulse.Lock.stable g).2 c.next

def checkPair (p r i j : Digit) :=
  rejects 7 (Exact.sendFast p (Ages.units 5)).ones (Normal.move p [i,j])
    (Exact.sendFast (p+r) [2]).ones

/-- A bit set at position j picks inlet 4, otherwise inlet 0.
These choices are hints only. The kernel checks each rejection. -/
def left (r i j : Digit) :=
  let masks : List Nat := [5,21,5,16,16, 27,19,27,17,27, 0,0,0,0,0, 15,15,15,15,15, 8,2,0,20,26]
  (masks[5*r.val+i.val]?.getD 0).testBit j.val

theorem checked : ∀r i j : Digit,checkPair (if left r i j then 4 else 0) r i j=true := by
  decide +kernel

theorem cannot2 (h : Data p m) {i j : Digit} (w : image m=[i,j]) :
    checkPair p (root m) i j≠true := by
  obtain ⟨s,q,t,a,e,d,f,g⟩ := h
  have u : act (send p m).ones s=t := (List.cons.inj f.1).2
  have b : safe s (send p m).ones (send q [2]).ones := by
    intro l r k
    subst s
    rw [Action.extend] at u
    subst t
    exact standard d f g e (Action.length _ _).symm
  intro z
  rw [checkPair,Exact.sendFast.eq,Exact.sendFast.eq,firstShift f,←w] at z
  have j : Normal.move p (image m)=(send p m).ones := by rw [translate]
  rw [j] at z
  have v := (Tail.Pulse.Lock.stable g).2
  rw [←u] at v
  exact refute2 z (Tail.Pulse.Lock.stable d).2 v b

theorem minimumThree (a : Data 4 m) (b : Data 0 m) : 3≤(image m).length := by
  have low := minimum a b
  cases w : image m with
  | nil => rw [w] at low; contradiction
  | cons i r =>
    cases r with
    | nil => rw [w] at low; contradiction
    | cons j r =>
      cases r with
      | nil =>
        have z := checked (root m) i j
        split at z
        · exact False.elim (cannot2 a w z)
        exact False.elim (cannot2 b w z)
      | cons k y => simp

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism.Ring
