import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialBoard

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Replace the encoded phase by a literal input. Walk from one phase to
the other by changing one cell at a time. The first successful transfer
identifies a bare physical selector and two adjacent layouts.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Wire
variable {p : Source}

def splice (p : Source) (k r : Nat) := fun j =>
  if j<r then install p k true false empty j else install p k false false empty j

def status (p : Source) (k r : Nat) :=
  applyAt p (2^k) (splice p k r) (pin p (k+1))

theorem test (p : Source) (k : Nat) (a : Bool) :
    applyAt p (2^k) (install p k a false empty) (pin p (k+1))=a := by
  have e : ∀j<pin p (k+1),install p k a false empty j=cell p (phase p k a) j := fun _ h => if_pos h
  have f : install p k a false empty (pin p (k+1))=false := by
    rw [install,payload,Rec.concat,if_neg (by omega),Rec.concat,if_pos (by omega)]
  have g := Machine.Fixed.delta (route p (2^k)) e
  have h := chosen p k a
  rw [delta,add] at h
  rw [f] at g
  exact (by decide : ∀x y z a : Bool,(x ^^ y)=(false ^^ z) → (y ^^ z)=a → x=a) _ _ _ _ g h

theorem sameSmall (p : Source) (k r : Nat) (j : Nat) (e : j<pin p k) : splice p k r j=false := by
  have g : ∀a,install p k a false empty j=false := by
    intro b
    have l := inc p k
    rw [install,payload,Rec.concat,if_pos (by omega),phase]
    split
    · rfl
    exact low p k _ e
  simp only [splice,g,ite_self]

theorem noEarly (p : Source) (k r : Nat) (e : r≤pin p k) : status p k r=false := by
  have g : splice p k r=install p k false false empty := by
    funext j
    by_cases h : j<r
    · rw [sameSmall p k r j (by omega)]
      exact (sameSmall p k 0 j (by omega)).symm
    rw [splice,if_neg h]
  rw [status,g,test]

theorem final (p : Source) (k : Nat) : status p k (pin p (k+1))=true := by
  have g : splice p k (pin p (k+1))=install p k true false empty := by
    funext j
    rw [splice]
    split
    · rfl
    simp only [install,payload,Rec.concat]
    rw [if_neg (by omega : ¬j<pin p (k+1)),if_neg (by omega : ¬j<pin p (k+1))]
  rw [status,g,test]

def chosenAt (p : Source) (k : Nat) := first (status p k) (pin p (k+1))
def pos (p : Source) (k : Nat) := chosenAt p k-1

theorem found (p : Source) (k : Nat) : status p k (chosenAt p k)=true := by
  by_cases e : status p k (chosenAt p k)=true
  · exact e
  have h := (before _ _).2.2 (Bool.eq_false_iff.mpr e) _ (Nat.le_refl _)
  exact False.elim (Bool.noConfusion (h.symm.trans (final p k)))

theorem limits (p : Source) (k : Nat) :
    pin p k<chosenAt p k ∧ chosenAt p k≤pin p (k+1) := by
  refine ⟨?_,(before _ _).1⟩
  by_cases e : chosenAt p k≤pin p k
  · exact False.elim (Bool.noConfusion ((found p k).symm.trans (noEarly p k _ e)))
  omega

theorem bounds (p : Source) (k : Nat) :
    pin p k≤pos p k ∧ pos p k<pin p (k+1) := by
  have h := limits p k
  unfold pos
  omega

def select (p : Source) (k : Nat) (a : Bool) :=
  splice p k (pos p k+a.toNat)

theorem hit (p : Source) (k : Nat) (a : Bool) :
    applyAt p (2^k) (select p k a) (pin p (k+1))=a := by
  change status p k (pos p k+a.toNat)=_
  have g := limits p k
  unfold pos
  cases a
  · apply (before (status p k) (pin p (k+1))).2.1
    change chosenAt p k-1+0<chosenAt p k
    omega
  rw [show chosenAt p k-1+true.toNat=chosenAt p k by change chosenAt p k-1+1=chosenAt p k;omega,found]

end Wire

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
