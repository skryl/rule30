import Rule30.CompassBellApertureSevenCircuitStep

/-!
A stage begins at a named cell of the ordinary orbit. In a separate
run from that snapshot, toggling just that cell reverses the next
computed value. All stages and all transits have this property.
-/
namespace Rule30.Watched.Control.Seven.Edge.Duet.Loop
open FeedRail

def instant (n k : Nat) := time n+delay k

structure Interaction (s : Row) (n r : Nat) (k : Slot) (a b : Bool) : Prop where
  current : run s (instant n k.val) (contact r k.val)=output a b k.val
  next : ∀ f : Bool,
    run (change (run s (instant n k.val)) (contact r k.val) f) (duration k)
      (contact r (k.val+1))=(output a b (k.val+1) ^^ f)

theorem timeStep (n : Nat) (k : Slot) :
    instant n k.val+duration k=instant n (k.val+1) := by
  rw [instant,instant,Nat.add_assoc,(bounds k false false).2.2.2.1]

theorem finishes (n : Nat) (k : Slot) :
    instant n (k.val+1)≤time (n+1) := by
  obtain ⟨_,_,_,_,u,_⟩ := bounds k false false
  unfold instant time;omega

theorem continuity (n r : Nat) :
    instant n 10=instant (n+1) 0 ∧ contact (r+1) 10=contact r 0 := by
  simp [instant,time,contact,delay,offset]
  all_goals omega

theorem Interaction.effect {s : Row} {n r : Nat} {k : Slot} {a b : Bool}
    (h : Interaction s n r k a b) :
    run s (instant n (k.val+1)) (contact r (k.val+1))=output a b (k.val+1) ∧
    run (flip (run s (instant n k.val)) (contact r k.val)) (duration k)
      (contact r (k.val+1))=(!output a b (k.val+1)) := by
  rw [←timeStep,run_add]
  exact ⟨by simpa [change] using h.next false,by simpa [change] using h.next true⟩

theorem near (n : Nat) (k : Slot) (a b : Bool) :
    Interaction (flight (n+1) a b) n 0 k a b := by
  have h := inspection n k a b
  have l : ∀ i : Int,i≤0 →
      run (flight (n+1) a b) (instant n k.val) i=wall (726+delay k.val) i := by
    intro i g
    have q := naturalLeft (d:=instant n k.val) (standard (n+1) a b)
      (fun j u => (information _ _ _).1 _ (by
        have e := timeStep n k
        have v := finishes n k
        omega)) i g
    rw [q,wall,wall,show instant n k.val%7=(726+delay k.val)%7 by unfold instant time;omega]
  refine ⟨(h _ (bounds k a b).1).trans (verified k a b).2.1,?_⟩
  exact action h l

theorem shifted (n r : Nat) (a b : Bool) :
    flight (n+1+r) a b=shift (15*r) (flight (n+1) a b) := by
  rw [flight,flight,←shifts,←Nat.left_distrib,show n+1+r+7=n+1+7+r by omega]

theorem changeShift (s : Row) (r k : Nat) (f : Bool) :
    change (shift (15*r) s) (contact r k) f=
      shift (15*r) (change s (contact 0 k) f) := by
  funext i
  cases f
  · rfl
  simp only [change,if_true,flip,shift,
    show i-↑(15*r:Nat)=contact 0 k ↔ i=contact r k by unfold contact;omega]

theorem atPosition (s : Row) (r k : Nat) :
    shift (15*r) s (contact r k)=s (contact 0 k) := by
  rw [shift,show contact r k-↑(15*r:Nat)=contact 0 k by unfold contact;omega]

theorem repeats (n r : Nat) (k : Slot) (a b : Bool) :
    Interaction (flight (n+1+r) a b) n r k a b := by
  have h := near n k a b
  rw [shifted]
  constructor
  · rw [moved,atPosition]
    exact h.current
  intro f
  rw [moved,changeShift,moved,atPosition]
  exact h.next f

theorem chain (N : Nat) (a b : Bool) :
    First (flight N a b) (arrival a b+70*N) ∧
    (∀ n<N,∀ k,Interaction (flight N a b) n (N-n-1) k a b) ∧
    run (flight N a b) (time N) 15=first a b := by
  refine ⟨natural N a b,?_,(generated N a b).1⟩
  intro n u k
  have h := repeats n (N-n-1) k a b
  rw [show n+1+(N-n-1)=N by omega] at h
  exact h

end Rule30.Watched.Control.Seven.Edge.Duet.Loop
