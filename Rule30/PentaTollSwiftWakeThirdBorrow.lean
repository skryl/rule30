import Rule30.PentaTollSwiftWakeThirdAlarm

/-!
Pick a physical 4 to 3 borrow and suppress just its generated
one. The following seven ticks restore the entire prefix through
the separator. The new upper digit then keeps the opposite phase.
This comparison is separate from the ordinary autonomous run.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
open ZeroReturn Carrier
set_option Elab.async false
set_option maxHeartbeats 2800000

def trial (x : Row) (s t : Nat) :=
  if s≤t then ray (invert (ray x s) 842461) (t-s) else ray x t

def Borrow (x : Row) (s : Nat) :=
  16846981≤s ∧ s%20=2 ∧ channel (mode x) (s+7)=true

variable {x : Row} {s t : Nat}

theorem atEdit (x : Row) (s : Nat) :
    trial x s s=invert (ray x s) 842461 := by simp [trial,Bell.origin]

theorem trialStep (x : Row) (i : Int) (l : s≤t) :
    trial x s (t+1) i=localRule (trial x s t (i-2)) (trial x s t (i-1)) (trial x s t i) := by
  rw [trial,if_pos (by omega),trial,if_pos l,show t+1-s=t-s+1 by omega,advance]

theorem west (x : Row) (s t : Nat) : Agree 842460 (trial x s t) (ray x t) := by
  by_cases e : s≤t
  · have h : Agree 842460 (invert (ray x s) 842461) (ray x s) := by
      intro i l
      rw [invert,if_neg (by omega)]
    have v := h.after (t-s)
    rwa [trial,if_pos e,show ray x t=ray (ray x s) (t-s) by rw [←Carrier.add,Nat.add_sub_of_le e]]
  rw [trial,if_neg e]
  exact fun _ _ => rfl

theorem Settled.rule (g : Settled x) (l : 16846960≤t) :
    ray x t 842460=ray x t 842461 := by
  have h : ray x (t+1) 842462=false := g.2.2.2 _ (by omega)
  have r : ray x t 842462=false := g.2.2.2 _ l
  rw [advance,r,localRule,Bool.or_false] at h
  exact (show ∀ a b : Bool,(a ^^ b)=false → a=b by decide) _ _ h

theorem Borrow.shape (q : Borrow x s) (g : Settled x) :
    ray x s 842461=true ∧
    (∀ i : Nat,1≤i → i≤5 → ray x (s+i) 842461=false) ∧
    ray x (s+6) 842461=true ∧ ray x (s+7) 842463=true := by
  obtain ⟨a,h,u⟩ := q
  have positions (i : Nat) :
      ray x (s+i) 842461=(107781:Nat).testBit ((2+i)%20) := by
    change ray x (s+i) (842462-1)=_
    rw [g.2.2.1 _ (by omega)]
    simp only [lane,show (s+i)%20=(2+i)%20 by omega]
  have z : ∀ i : Fin 6,1≤i.val → (107781:Nat).testBit ((2+i.val)%20)=false := by decide
  exact ⟨(positions 0).trans (by decide),fun i m n =>
    (positions i).trans (z ⟨i,by omega⟩ m),(positions 6).trans (by decide),
    (g.saved (by omega)).trans u⟩

theorem Borrow.restored (q : Borrow x s) (g : Settled x) (l : s<t) :
    trial x s t 842461=ray x t 842461 := by
  have r := q.1
  have fixed (d : Nat) : trial x s (s+1+d) 842461=ray x (s+1+d) 842461 := by
    induction d with
    | zero =>
      rw [Nat.add_zero,trialStep _ _ (by omega),west _ _ _ _ (by decide),west _ _ _ _ (by decide),
        advance,show (842461:Int)-1=842460 by decide,g.rule (by omega),(q.shape g).1]
      simp [localRule]
    | succ d ih =>
      rw [←Nat.add_assoc,trialStep _ _ (by omega),west _ _ _ _ (by decide),
        west _ _ _ _ (by decide),ih,advance]
  simpa [show s+1+(t-(s+1))=t by omega] using fixed (t-(s+1))

theorem Borrow.disturbed (q : Borrow x s) (g : Settled x) :
    ∀ i : Nat,1≤i → i≤6 → trial x s (s+i) 842462=true := by
  have r := q.1
  obtain ⟨a,h,_,_⟩ := q.shape g
  intro i p u
  induction i with
  | zero => omega
  | succ i ih =>
    rw [←Nat.add_assoc,trialStep _ _ (by omega),show (842462:Int)-2=842460 by decide,
      show (842462:Int)-1=842461 by decide,west _ _ _ _ (by decide),g.rule (by omega)]
    by_cases e : i=0
    · subst i
      have z : ray x s 842462=false := g.2.2.2 _ (by omega)
      simp [atEdit,invert,a,z,localRule]
    rw [h _ (by omega) (by omega),ih (by omega) (by omega)]
    simp [localRule]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
