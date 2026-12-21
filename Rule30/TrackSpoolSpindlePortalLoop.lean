import Rule30.TrackSpoolSpindlePortalStop

/-!
One instruction reads a fresh input bit. The resulting count,
once tested, supplies an arbitrary number of steps to the moving
register. The very same initial line witnesses multiple transitions
at each layer whose period fits before release. No choice of a
later control or its upper bit is an argument to the encoder.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Board
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
open HeadPilot (q)

def script (k : Nat) : List Op :=
  Op.add false :: Restart.amplifier false (32*k-1)
def atBlock (j m : Nat) := 2^j*(15+m)-15

theorem test (k : Nat) (a : Bool) (p : 0<k) :
    Restart.Valid (script k) (0,a) ∧ Board.count (script k) a=32*(if a then k else 0) := by
  have z := Restart.select ((Op.add false).eval (0,a)) false (32*k-1)
  refine ⟨⟨trivial,z.1⟩,?_⟩
  rw [Board.count,script,Restart.finish,z.2]
  cases a <;> simp [Restart.Op.eval,Restart.bit] <;> omega

theorem trigger (k : Nat) (a : Bool) (p : 0<k) :
    let stop := 15*(if a then k else 0)
    (∀s,s≤stop → localAt (script k) a 0 (visit s+1) (-1)=decide (s=stop)) ∧
    localAt (script k) a 0 (visit stop+2) (-3)=stage (script k) a 0 stop (-3) := by
  have u := test k a p
  refine ⟨fun s l=>(release u.1 0 u.2 l).1,?_⟩
  rw [(release u.1 0 u.2 (Nat.le_refl _)).2.2,decide_eq_false (by omega),Bool.xor_false]

theorem address (j m : Nat) :
    value 0 (atBlock j m)=2^j*(15+m) ∧
    atBlock j (m+1)=atBlock j m+2^j := by
  have l : 15+m≤2^j*(15+m) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  unfold value atBlock
  rw [←Nat.add_assoc 15 m 1,Nat.mul_succ (2^j) (15+m)];have := Nat.two_pow_pos j;omega

theorem available (j m : Nat) {k : Nat} (l : 2^j*(m+2)≤k) :
    visit (atBlock j m+2^j)≤date (Board.count (script k) true) := by
  have d := Nat.two_pow_pos j
  have u := Nat.le_mul_of_pos_right (2^j) (show 0<m+2 by omega)
  rw [(test k true (by omega)).2,if_pos rfl,(aligned k).2,←(address j m).2]
  unfold visit atBlock
  rw [Nat.mul_add (2^j) 15 (m+1)]
  rw [Nat.mul_succ (2^j) (m+1)] at l
  have h := Nat.le_mul_of_pos_right (2^j) (show 0<m+1 by omega)
  omega

theorem cycle (j m : Nat) {k : Nat} (l : 2^j*(m+2)≤k) :
    let read := fun t=>stage (script k) true 0 (atBlock j t)
    lo j (read m)=decide (m%2=0) ∧ lo j (read (m+1))=(!lo j (read m)) ∧
    hi j (read (m+1))=(hi j (read m) ^^ changeAt j (read m)) ∧
    Controls (read (m+1)) j (15+(m+1)) := by
  have u := Nat.mul_pos (Nat.two_pow_pos j) (show 0<m+2 by omega)
  have e := advance (test k true (by omega)).1 (available j m l) (address j m).1
  rw [←(address j m).2,show decide ((15+m)%2=1)=decide (m%2=0) by
    rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff];omega] at e
  exact e

theorem altered (j m : Nat) {k : Nat} (l : 2^j*(m+2)≤k) :
    let y := stage (script k) true 0 (atBlock j m)
    let z := stage (script k) true 0 (atBlock j (m+1))
    let w := Ruler.frame (swap j y) (32*2^j)
    lo j (swap j y)=(!lo j y) ∧ hi j (swap j y)=hi j y ∧
    hi j w=(!hi j z) ∧ Controls w j (15+m+2) := by
  have u := Nat.mul_pos (Nat.two_pow_pos j) (show 0<m+2 by omega)
  have e := trial (test k true (by omega)).1 (available j m l) (address j m).1
  rw [←(address j m).2] at e
  exact ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.2.1⟩

end Board

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
