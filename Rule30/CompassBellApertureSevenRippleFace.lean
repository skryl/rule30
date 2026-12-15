import Rule30.CompassBellApertureSevenRippleTransit

namespace Rule30.Watched.Control.Seven.Edge.Ripple
open FeedRail
open Twist (Front Lane endSite command)

def site (r : Nat) : Int := 15*r+74

theorem switched (x : Nat) : flip (row x) 59=row (invert x) := by
  funext j
  rw [flip,row,row]
  by_cases h : 1≤j
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,j=1+↑k := ⟨(j-1).toNat,by omega⟩
    rw [right,right,invert,index,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases b : k=58
    · subst k;rw [if_pos (by decide)];simp
    rw [if_neg (by omega)]
    simp [b,Ne.symm b]
  rw [if_neg (by omega),left _ _ (by omega),left _ _ (by omega)]

theorem shifted (r x : Nat) :
    flip (row (train (r+1) x)) (site r)=row (train (r+1) (invert x)) := by
  rw [shiftTrain,shiftTrain,←switched]
  funext i
  simp only [flip,shift,show i-↑(15*(r+1):Nat)=59 ↔ i=site r by unfold site;omega]

variable {s : Row} {r : Nat} {b : Bool}

theorem fresh (h : Front s (r+5) b) (m : Nat) :
    ∃ z,z.testBit index=b ∧
      (∀ i : Int,i≤m → run (command keep r s) 28 i=row (train (r+1) z) i) ∧
      ∃ y,Onward y ∧ Gap (row (extend (invert z))) 252 (row (Twist.half (!b) y)) := by
  obtain ⟨x,u,v⟩ := h (m+28)
  obtain ⟨z,a,g,w⟩ := contact u b
  have l := transport (r+1) g
  rw [Rotor.trainAdd] at l
  have f : ∀ i : Int,i≤↑(m+28:Nat) →
      command keep r s i=row (train (r+3) (Twist.window keep b x)) i := by
    intro i p
    rw [Twist.window,←Twist.applyCommand,command,command,v i p]
  refine ⟨z,a,?_,w⟩
  intro i p
  rw [cone f _ i (by omega),l.eq]

theorem visible (h : Front s (r+5) b) : run (command keep r s) 28 (site r)=b := by
  obtain ⟨z,a,e,_⟩ := fresh h (15*r+74)
  rw [e _ (by unfold site;omega),shiftTrain,shift,
    show site r-↑(15*(r+1):Nat)=1+↑index by unfold site index;omega,row,right,a]

theorem edit (h : Front s (r+5) b) (m : Nat) :
    ∃ z,(∀ i : Int,i≤m →
      flip (run (command keep r s) 28) (site r) i=row (train r (extend z)) i) ∧
      ∃ y,Onward y ∧ Gap (row (extend z)) 252 (row (Twist.half (!b) y)) := by
  obtain ⟨z,_,e,w⟩ := fresh h m
  refine ⟨invert z,?_,w⟩
  intro i l
  rw [train_step,←shifted,flip,flip,e i l]

theorem onward (h : Front s (r+5) b) :
    Front (run (flip (run (command keep r s) 28) (site r)) 252) r (!b) := by
  intro m
  obtain ⟨z,e,y,p,g⟩ := edit h (m+252)
  exact ⟨y,p,fun i l => by rw [cone e _ _ (by omega),(transport r g).eq]⟩

theorem during (h : Front s (r+5) b) :
    Lane (flip (run (command keep r s) 28) (site r)) 252 (endSite r) := by
  obtain ⟨z,e,y,p,g⟩ := edit h (15*r+252)
  have t : Stable (row (extend z)) := fun _ l => left _ _ l
  intro d l i u
  rw [cone e _ _ (by unfold endSite at *;omega),shiftTrain,moved,shift,
    Duet.Loop.naturalLeft (d:=d) t (fun j w => g.silent _ (by omega)) _
      (by unfold endSite at *;omega),wall,wall,
    show (i-↑(15*r:Nat))%15=i%15 by omega]

end Rule30.Watched.Control.Seven.Edge.Ripple
