import Rule30.DoubleRelayDigitIndex

/-!
A whole arithmetic round, including both transfers and the raw cell
at the zero test. It can be applied again to its own output without
resetting any part of the orbit.
-/
namespace Rule30.Two.RelayDigit
open Feedback.Five (Device)
open Recurrent

def Active (p : Table) (j : Job) (q : Label) (d : Nat) (z : Row) : Prop :=
  ∃ x, Ready p j q d x ∧ z=board j d x

variable {p : Table} {j : Job} {q : Label} {w d t : Nat} {x z : Row} {c : Bool}

theorem active (p : Table) (w : Nat) (q : Label) :
    Active p (work w) q (pad (train p (work w))) ((encoding p).row (input w q)) :=
  ⟨_,prepared p w q,installed p w q⟩

theorem Active.view (a : Active p j q d z) : View p (j.source q) z := by
  obtain ⟨x,h,rfl⟩ := a
  exact RelayDigit.view h

theorem Active.observe (a : Active p j q d z) : probe z (center j d)=q := by
  obtain ⟨x,h,rfl⟩ := a
  exact h.observe

theorem Active.flip (a : Active p j (true,c) d z) :
    Active p j (true,!c) d (toggle z (center j d+7)) := by
  obtain ⟨x,h,rfl⟩ := a
  exact ⟨_,h.flip,flip_board j d x⟩

theorem Active.next (a : Active p j q d z) (l : j.done=false) :
    Active p j.next (j.apply p q) d (run z j.duration) := by
  obtain ⟨x,h,rfl⟩ := a
  exact ⟨_,h.next l,shift p l x d⟩

theorem Active.load (x y : Nat) (a : Active p (.load x y) q d z) (l : 0<x+y) :
    Active p (.pair (x+y) 0) q d (run z (130*(y+1))) := by
  induction y generalizing x z with
  | zero =>
    cases x with
    | zero => omega
    | succ x => exact a.next rfl
  | succ y ih =>
    rw [show 130*(y+1+1)=130+130*(y+1) by omega,run_add,show x+(y+1)=x+1+y by omega]
    exact ih _ (a.next (by cases x <;> rfl)) (by omega)

def tail (w : Nat) := Job.pair (w%2) (w/2)

theorem Active.pairs (n u : Nat) (a : Active p (.pair n u) q d z) :
    Active p (.pair (n%2) (u+n/2)) q d (run z (130*(n/2))) := by
  induction n using Nat.strongRecOn generalizing u z with
  | ind n ih =>
    rcases n with _|(_|n)
    · exact a
    · exact a
    rw [show 130*((n+2)/2)=130+130*(n/2) by omega,run_add,
      show (n+2)%2=n%2 by omega,show u+(n+2)/2=u+1+n/2 by omega]
    exact ih n (by omega) (u+1) (a.next rfl)

def fillTime (w : Nat) := 130*(w+1)
def pairTime (w : Nat) := 130*(w+1+w/2)
def period (w : Nat) := 130*(w+4+w/2)
def testAge (w : Nat) (q : Label) := if low w || q.2 then 130 else 0
def testTime (w : Nat) (q : Label) := pairTime w+testAge w q
def sensor (w : Nat) (q : Label) (d : Nat) :=
  center (tail w) d-(if low w || q.2 then (60:Int) else 0)+7

def tested (w : Nat) (q : Label) : Config PC :=
  ⟨if exit (low w) q then .second q else .first q,0,(w+q.2.toNat)/2⟩

theorem lastTurn (w : Nat) : (tail w).turn=some (low w) ∧
    (tail w).next=work (w/2) ∧ (tail w).done=false ∧ (tail w).duration=390 := by
  rcases (show w%2=0 ∨ w%2=1 by omega) with h|h <;>
    simp [tail,Job.turn,Job.next,Job.done,Job.duration,h,work,low]

theorem Active.loaded (a : Active p (work w) q d z) (l : 0<w) :
    Active p (.pair w 0) q d (run z (fillTime w)) := by
  have h := a.load 0 w (by omega)
  rw [Nat.zero_add] at h
  exact h

theorem Active.transferred (a : Active p (work w) q d z) (l : 0<w) :
    Active p (tail w) q d (run z (pairTime w)) := by
  have h := (a.loaded l).pairs w 0
  rw [Nat.zero_add,← run_add,show fillTime w+130*(w/2)=pairTime w by unfold fillTime pairTime;omega] at h
  exact h

theorem Active.returned (a : Active p (work w) q d z) (l : 0<w) :
    Active p (work (w/2)) (advance p (low w) q) d (run z (period w)) := by
  obtain ⟨u,v,s,r⟩ := lastTurn w
  have h := (a.transferred l).next s
  rw [v,Job.apply,u,r,← run_add,show pairTime w+390=period w by unfold pairTime period;omega] at h
  exact h

private theorem member {t i : Nat} {s v : Config PC} {xs : Line}
    (c : Chain p j q t s xs) (h : find i xs=some v) : ∃ ys, Chain p j q i v ys := by
  induction c with
  | move _ _ _ _ more ih =>
    rw [find] at h
    split at h
    · rename_i r;subst i
      have u := Option.some.inj h;subst v
      exact ⟨_,more⟩
    exact ih h
  | _ => contradiction

theorem Active.checked (a : Active p j q d z) {s : Config PC}
    (h : checkpoint p j q t=some s) : View p s (run z t) := by
  obtain ⟨x,hx,rfl⟩ := a
  rw [checkpoint] at h
  split at h
  · rename_i r;subst t;rw [run,← Option.some.inj h];exact RelayDigit.view hx
  obtain ⟨_,e⟩ := member (table p j q) h
  exact .point hx e

theorem zero (p : Table) (w : Nat) (q : Label) :
    checkpoint p (tail w) q (testAge w q)=some (tested w q) := by
  rcases q with ⟨g,c⟩
  rcases (show w%2=0 ∨ w%2=1 by omega) with h|h <;> cases c <;>
    simp [checkpoint,tail,testAge,low,h,Job.source,trace,Job.times,labels,find,
      Two.step,program,tested,exit,Bool.toNat] <;> omega

theorem Active.tested (a : Active p (work w) q d z) (l : 0<w) :
    View p (tested w q) (run z (testTime w q)) ∧
    run z (testTime w q) (sensor w q d)=exit (low w) q := by
  have g := a.transferred l
  rw [testTime,run_add]
  refine ⟨g.checked (zero _ _ _),?_⟩
  obtain ⟨x,r,v⟩ := g
  rw [v,testAge,sensor]
  split
  · have f := (r.decision (lastTurn w).2.2.1 (lastTurn w).1).1
    have g := congrArg (fun q : Label => q.2) f
    simpa only [probe,twist] using g
  rename_i e
  have u : low w=false := by cases b : low w <;> simp [b] at e ⊢
  rw [Int.sub_zero,run,r.credit,u,exit,Bool.xor_false]

theorem round (a : Active p (work w) q d z) (l : 0<w) :
    View p (entry w q) z ∧
    View p (loaded w q) (run z (fillTime w)) ∧
    View p (tested w q) (run z (testTime w q)) ∧
    run z (testTime w q) (sensor w q d)=exit (low w) q ∧
    Active p (work (w/2)) (p.jump q (exit (low w) q)) d (run z (period w)) :=
  ⟨a.view,(a.loaded l).view,(a.tested l).1,(a.tested l).2,a.returned l⟩

end Rule30.Two.RelayDigit
