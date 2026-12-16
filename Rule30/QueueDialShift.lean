import Rule30.QueueDialContrast

/-!
Shift the initial row by a physical time P*u without translating
the detector. Multiplying the strobe period by 2^d times an odd
number moves the tap index by d. The proof uses the full unedited
trajectory, including the displacement of each physical tap.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Shift
open Ruler (frame)
open Fast (Clock)

def scale (d o : Nat) := 2^d*o

variable (c : Clock) (u d o : Nat)

theorem frameAt (n : Nat) (i : Int) :
    frame (run c.x (c.P*u)) (c.P*n) (i+↑(c.P*u))=c.row (u+n) i := by
  rw [Clock.row,frame,frame,←run_add,Nat.mul_add,Int.natCast_add,Int.add_assoc]

theorem rawAt (i : Int) : run c.x (c.P*u) (i+↑(c.P*u))=c.row u i := rfl

theorem front (odd : o%2=1) (j : Nat) :
    Rightmost (frame (run c.x (c.P*u)) (c.P*scale d o*2^j)) (run c.x (c.P*u))
      (c.tap (d+j)+↑(c.P*u)) := by
  have e : c.P*scale d o*2^j=c.P*(2^(d+j)*o) := by
    rw [scale,Nat.pow_add,Nat.mul_assoc,Nat.mul_right_comm (2^d)]
  constructor
  · rw [e,frameAt,rawAt,c.stride,decide_eq_true odd,Bool.xor_true]
    simp
  intro i h
  obtain ⟨r,rfl⟩ : ∃r:Int,i=r+↑(c.P*u) := ⟨i-↑(c.P*u),by omega⟩
  rw [e,frameAt,rawAt]
  exact c.periodic _ _ _ _ (by omega)

def clock (odd : o%2=1) (e : Nat) : Clock where
  x := run c.x (c.P*u)
  P := c.P*scale d o
  d := c.d+↑(c.P*u)
  E := e
  B j := c.distance (d+j)
  H i hi := by
    obtain ⟨r,rfl⟩ : ∃r:Int,i=r+↑(c.P*u) := ⟨i-↑(c.P*u),by omega⟩
    rw [frameAt,rawAt,c.fixed _ _ (by omega),c.fixed _ _ (by omega)]
  L j := by
    rw [show c.d+↑(c.P*u)-↑(c.distance (d+j))=c.tap (d+j)+↑(c.P*u) by unfold Clock.tap;omega]
    exact (front c u d o odd j).1

variable (odd : o%2=1) (e : Nat)

theorem tap (j : Nat) :
    (clock c u d o odd e).tap j=c.tap (d+j)+↑(c.P*u) :=
  ((clock c u d o odd e).change j).unique (front c u d o odd j)

theorem loaded {p : CTS.Program} (a : Binary.Loaded c p) :
    Binary.Loaded (clock c u d o odd e) p := by
  apply Eq.trans _ a
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  change run c.x (c.P*u) (c.d+↑(c.P*u)+↑i.val)=c.x (c.d+↑i.val)
  rw [show c.d+↑(c.P*u)+↑i.val=c.d+↑i.val+↑(c.P*u) by omega,rawAt,c.fixed _ _ (by omega)]

theorem bit (j n : Nat) :
    (clock c u d o odd e).row n ((clock c u d o odd e).tap j)=
    c.row (u+scale d o*n) (c.tap (d+j)) := by
  rw [tap]
  change frame (run c.x (c.P*u)) (c.P*scale d o*n) _=_
  rw [Nat.mul_assoc,frameAt]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Shift
