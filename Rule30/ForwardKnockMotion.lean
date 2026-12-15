import Rule30.ForwardKnockClean

/-!
During the first write trip the two walkers move at proportional
speeds. When the writer returns to zero the other walker has
exactly its original displacement. Between the arm pulse and
that return the second walker crosses zero once.
-/
namespace Rule30.ForwardKnock
open Rotor.Front.Pair.Compass
open Queue (budget)
open ForwardBounce (Desk)
open ForwardRhythm (Edge Signal Trip outbound width unit)
open ForwardLocal (now Steps Home steps)

def Follow (d : Nat) (z : Edge) (x : Desk) (i : Int) (b : Bool) (u t : Nat) :=
  let k := multiple x
  ∃ a r y m, Signal d z 0 a ∧ Signal d z 1 r ∧ now d x<a ∧ a<r ∧ r<t ∧ t<u ∧
    Steps (k*2) i (a-now d x) y ∧ Steps (k*outbound b) y (r-a) m ∧
    Home (k*2) r m t ∧ Steps (k*2) 0 (u-t) i

variable {d n t u r s : Nat} {i v y : Int} {z : Edge} {x : Desk} {b : Bool}

theorem speeds (x : Desk) (b : Bool) :
    0<multiple x*2 ∧ multiple x*2≤4 ∧ -30≤multiple x*outbound b ∧
      multiple x*outbound b<0 := by
  unfold multiple
  split <;> cases b <;> decide

theorem linear (h : Home v r y u) : r≤u ∧ y+v*((u:Int)-r)=0 := by
  induction h with
  | stop => simp
  | @tick t x u _ _ ih =>
    rw [Int.ofNat_succ,show (u:Int)-(t+1)=u-t-1 by omega] at ih
    rw [Int.mul_sub,Int.mul_one] at ih
    omega

theorem Follow.unique (f : Follow d z x i b u t) (g : Follow d z x i b u s) : t=s := by
  obtain ⟨_,_,_,_,a,b,_,_,_,_,c,e,h,_⟩ := f
  obtain ⟨_,_,_,_,a',b',_,_,_,_,c',e',h',_⟩ := g
  obtain rfl := a.unique a'
  obtain rfl := b.unique b'
  obtain rfl := c.exact.trans c'.exact.symm
  obtain rfl := e.exact.trans e'.exact.symm
  exact h.unique h'

theorem follow (f : Trip d z 0 2 (outbound b) (now d x) u)
    (g : Signal d z 1 r) (l : r<t) (e : t+lead x*budget d (unit n)=u)
    (j : t<u) : Follow d z x (width d n) b u t := by
  obtain ⟨a,_,_,m,q,h,o,p,c,k,w⟩ := f
  obtain rfl := g.unique h
  have u' := (linear w).2
  rw [k.exact,c.exact] at u'
  refine ⟨a,_,_,_,q,g,o,p,l,j,steps ..,steps ..,?_,?_⟩
  · refine ForwardRhythm.returnTo (Int.ne_of_gt (speeds x b).1) (Nat.le_of_lt l) ?_
    rw [lead] at e
    unfold multiple width
    simp only [Int.mul_assoc]
    split <;> rename_i M
    · rw [if_pos M] at e;omega
    rw [if_neg M] at e
    omega
  have a' := steps (multiple x*2) 0 (u-t)
  rw [show width d n=0+multiple x*2*↑(u-t) by
    rw [lead] at e
    unfold multiple width
    split <;> rename_i M
    · rw [if_pos M] at e;omega
    rw [if_neg M] at e;omega]
  exact a'

end Rule30.ForwardKnock
