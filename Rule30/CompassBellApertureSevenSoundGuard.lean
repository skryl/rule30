import Rule30.CompassBellApertureSevenSoundRelay

/-!
One static clearance at a prescribed eastern address. A guard before
the sender locks a station immediately. Beyond the sender, the same
clearance leaves the blank exterior untouched. The entire western
half remains the unmodified 533-site medium in either case.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)
open Canal.Compare (origin slab)

def post (n : Nat) := Canal.site (13*n+6)
def valve (n : Nat) := post n+7
def masked (n m : Nat) (b : Bool) := trial (sender m b) (valve n) false

theorem offset (n : Nat) : post n=533*↑n+246 := by unfold post Canal.site;omega

theorem mounted (n m : Nat) (b : Bool) : Lower (masked n m b) 0 0 := by
  intro i
  rw [masked,trial,if_neg (by unfold valve;rw [offset];omega),lower]

theorem openGate {m n : Nat} (h : m≤n) (b : Bool) : masked n m b=sender m b := by
  have f : sender m b (valve n)=false := by
    rw [sender,Canal.board,Canal.lay,if_neg (by unfold valve;rw [offset];unfold Canal.site;omega)]
    have g : Canal.fuel [b]<2^70 := by cases b <;> decide +kernel
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le g
      (Nat.pow_le_pow_right (by decide) (by unfold valve;rw [offset];unfold Canal.site;omega)))
  funext i
  rw [masked,trial]
  split
  · subst i;exact f.symm
  rfl

private theorem matchBase {m : Nat} (b : Bool) (i : Int) (l : i≤533*↑m) :
    sender m b i=Canal.Compare.base i := by
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=origin m-↑j := ⟨(origin m-i).toNat,by unfold origin;omega⟩
  rw [sender,Canal.board,Canal.Compare.intact,show origin m=Canal.site (13*m) by
    unfold origin Canal.site;omega,Canal.lower]

theorem frontier {n m : Nat} (h : n<m) (b : Bool) : Lower (masked n m b) (post n) 7 := by
  have e := (Canal.Compare.intact (n+1)).west.west.west.west.west.west.west
  rw [show origin (n+1)-41-41-41-41-41-41-41=post n by rw [offset];unfold origin;omega] at e
  intro i
  rw [masked,trial,if_neg (by unfold valve;omega),matchBase _ _ (by rw [offset];omega),e]

theorem closed {n m : Nat} (h : n<m) (b : Bool) : Canal.Locked (masked n m b) (post n) 7 := by
  refine ⟨frontier h b,679,by decide,?_⟩
  have z : ∀ i : Fin 11,(if i.val=6 then false else slab.testBit (246+i.val))=
      (679:Nat).testBit i.val := by decide +kernel
  intro i l
  simp only [masked,trial,show post n+1+↑i=valve n ↔ i=6 by unfold valve;omega]
  rw [
    matchBase _ _ (by rw [offset];omega),Canal.Compare.base,offset,
    show ((533*(n:Int)+246+1+↑i-1)%533).toNat=246+i by omega]
  exact (z ⟨i,l⟩).symm

theorem blocked {n m : Nat} (h : n<m) (b : Bool) :
    ¬alarm.eventually (masked n m b) := Canal.absent (closed h b).forever

theorem marked (n m : Nat) (b : Bool) :
    alarm.eventually (masked n m b) ↔ b=true ∧ m≤n := by
  by_cases v : m≤n
  · rw [openGate v,and_iff_left v]
    exact (resolved none m b).trans (and_iff_left (fun _ e => by contradiction))
  exact iff_of_false (blocked (by omega) b) (fun g => v g.2)

end Rule30.Watched.Control.Seven.Edge.Sound
