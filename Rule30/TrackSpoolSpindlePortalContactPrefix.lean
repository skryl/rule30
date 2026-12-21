import Rule30.TrackSpoolSpindlePortalContactSequence

/-!
The first high literal in the array survives arbitrary prewinding
and all earlier scans. At the selected launch it is the first
occupied site. Lower slots can have changed in the meantime.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
open HeadContact (Clear)
variable {v : List Op} {k n d : Nat} {w : Tape}

def Zero (w : Tape) (d : Nat) := ∀i,i<d → w i=false

theorem Zero.same (q : Zero w d) (l : d≤n) (v : List Op) (a : Bool) :
    ∀z,slot d<z → array v n a w z=raw v a z := by
  intro z r
  rw [number] at r
  rw [array,if_neg (by rw [limit];omega),flag]
  by_cases e : z≤ -4 ∧ z%2=0
  · rw [q _ (by omega),Bool.and_false,Bool.xor_false]
  rw [decide_eq_false e,Bool.false_and,Bool.xor_false]

theorem Open.under (h : Open v k n) (a : Bool) (z : Int)
    (l : lowest n<z) (r : z< -2) :
    Ruler.frame (raw v a) (Restart.delay v+15*k) z=false := by
  obtain ⟨p,t⟩ := supplies (h.valid a)
  rw [Ruler.add]
  have u := follow p (t z) (h.time a) z (Int.le_refl _) (by omega)
  rw [limit] at l
  exact u.trans (h.gap _ (by omega) r)

theorem Open.path (h : Open v k n) (q : Zero w d) (a : Bool) (l : d≤n) :
    Clear (armed v k n a w) (-2) (2*d+1) := by
  intro z r p
  rw [armed,Ruler.same (a:=slot d+1) (fun i g=>q.same l v a i (by omega)) _ z
    (by rw [number];omega)]
  exact h.under a z (by rw [limit];omega) p

theorem Open.upTo (h : Open v k n) (q : Zero w d) (a : Bool) (l : d<n) :
    Clear (armed v k n a w) (-2) (2*(d+1)) := by
  intro z r p
  rw [armed,Ruler.same (a:=slot d+1) (fun i g=>q.same (by omega : d≤n) v a i (by omega))
    _ z (by rw [number];omega)]
  exact h.under a z (by rw [limit];omega) p

theorem Open.pin (h : Open v k n) (q : Zero w d) (a : Bool) (l : d<n) :
    armed v k n a w (slot d)=w d := by
  have u := east v
  have f := h.under a (slot d) (by rw [limit,number];omega) (by rw [number];omega)
  have c := q.same (by omega : d≤n) v a
  have e := direct v n a w l
  rw [Contact.common v false a (slot d) (by rw [number];omega)] at e
  rw [armed]
  cases r : w d
  · rw [r,Bool.xor_false] at e
    refine (Ruler.same (a:=slot d) ?_ _ _ (Int.le_refl _)).trans f
    intro z m
    by_cases p : z=slot d
    · exact p.symm ▸ e
    exact c _ (by omega)
  rw [r] at e
  have g : Rightmost (array v n a w) (raw v a) (slot d) := by
    refine ⟨?_,c⟩
    rw [e];cases raw v a (slot d) <;> decide
  have b := (Ruler.front g (Restart.delay v+15*k)).1
  rw [f] at b
  exact (show ∀t : Bool,t≠false → t=true by decide) _ b

end Contact

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
