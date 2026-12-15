import Rule30.CompassGrowthCounterRaceFeedbackIntervene

/-!
A live marker at any phase can receive the next independently timed
probe. The mask is uniformly preserved up to contact. Time s is
absolute, k counts ordinary ticks from that row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade
open Queue.Flare (lit bit)
open Center.Reverse (word short)

def Stamp (s : Nat) (z : Row) := (limit (s%11)).testBit (word z 6 9)=true
def Low (x y : Row) := ∀ j<6,x j=y j
def mask (s : Nat) (z : Row) : Row := fun j => if j<6 then run ether s j else z j
def Ideal (p s n : Nat) (z : Row) := Low z (run (feed p n) s) ∧ Stamp s z

variable {p s n k : Nat} {z : Row}

theorem background (s : Nat) : Queue.Flare.Base (run ether s) 6 (color (s%11)) := by
  intro j _
  rw [periodic]
  apply Queue.Flare.same
  unfold color
  omega

theorem Stamp.held (a : Stamp s z) : Held (mask s z) (s%11) := by
  constructor
  · intro j h
    rw [mask,if_pos h];exact background s _ h
  rw [Center.words_equal (x:=mask s z) (y:=z) (b:=6)
    (fun i _ => by rw [mask,if_neg (by omega)])]
  exact a

theorem Stamp.after (a : Stamp s z) (k : Nat) : Held (run (mask s z) k) ((s+k)%11) := by
  rw [show (s+k)%11=(s%11+k)%11 by omega]
  exact heldAfter a.held (by omega) _

theorem Ideal.high (a : Ideal p s n z) (k : Nat) {j : Int} (u : ray p n+↑(s+k:Nat)<j) :
    run z k j=run (mask s z) k j := by
  apply light_cone
  intro i l _
  rw [mask]
  split
  · rename_i h
    rw [a.1 _ h,behind _ _ (by omega)]
  rfl

theorem Ideal.stamps (a : Ideal p s n z) (h : s+k≤visit p n) :
    Stamp (s+k) (run z k) := by
  rw [Stamp,Center.words_equal (x:=run z k) (y:=run (mask s z) k) (b:=6)
    (fun i _ => a.high _ (by unfold ray;omega))]
  exact (a.2.after k).2

theorem Ideal.low (a : Ideal p s n z) (h : s+k≤visit p n) :
    Low (run z k) (run (feed p n) (s+k)) := by
  intro j l
  induction k generalizing j with
  | zero => exact a.1 _ l
  | succ k ih =>
    by_cases u : ray p n+↑(s+(k+1):Nat)<j
    · rw [a.high _ u,behind _ _ u,(a.2.after _).1 _ l,periodic]
      apply Queue.Flare.same
      unfold color
      omega
    rw [←Nat.add_assoc,run,run,step,step,ih (by omega) _ (by omega),ih (by omega) _ l]
    by_cases d : j+1<6
    · rw [ih (by omega) _ d]
    have f : run (feed p n) (s+k) j=true := by
      unfold ray at u
      have eq : j=5 := by omega
      have eq' : s+k=visit p n-1 := by omega
      rw [eq,behind _ _ (by unfold ray;omega),periodic,eq',
        Queue.Flare.same (j:=212) (by unfold visit base;omega)]
      decide +kernel
    rw [localRule,localRule,f,Bool.true_or,Bool.true_or]

theorem Ideal.contact (a : Ideal p s n z) (h : s≤visit p n) :
    Contact p n (run z (visit p n-s)) := by
  have e := Nat.add_sub_of_le h
  have f := a.low (k:=visit p n-s) (by omega)
  have g := a.stamps (k:=visit p n-s) (by omega)
  rw [e] at f
  rw [Stamp,e,show visit p n%11=6 by unfold visit base;omega] at g
  exact ⟨f,g⟩

theorem Ideal.through (a : Ideal p s n z) (l : s≤visit p n) (h : s+k≤finish p n) :
    Low (run z k) (run (feed p n) (s+k)) := by
  by_cases e : s+k≤visit p n
  · exact a.low e
  · have f := ((a.contact l).track (k:=s+k-visit p n) (by unfold finish at h;omega)).1
    rw [←run_add,Nat.add_sub_of_le (by omega),show visit p n-s+(s+k-visit p n)=k by omega] at f
    exact f

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade
