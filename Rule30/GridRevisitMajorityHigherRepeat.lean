import Rule30.GridRevisitMajorityHigherRule
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialWireLoop

/-!
The write can start a further serial computation. A receiver prepared once works for every enabled arrival at the chosen spacing. The count above those low bits is arbitrary.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Lever.Repeat
open Field.Crystal

variable {x y z : Tape} {n k j l a : Nat} {b d : Bool}

def output (n k : Nat) := ray n (index k)+1
def delay (k a : Nat) := epoch k a+wait k
def stride (l a : Nat) := 2^(l+2)*a
def stage (k : Nat) (d : Bool) (z : Tape) :=
  passes (Rec.concat (steps (register k d empty) (wait k)) (index k+2) z) (wait k)

theorem tail (x : Tape) (n t j : Nat) :
    steps x t (n+2*t+j)=steps (drop x n) t (2*t+j) := by
  induction t generalizing j with
  | zero => simp [steps,drop]
  | succ t ih =>
    rw [steps,steps,show n+2*(t+1)+j=n+2*t+j+2 by omega,
      show 2*(t+1)+j=2*t+j+2 by omega,push,push,
      Nat.add_assoc (n+2*t) j 2,Nat.add_assoc (2*t) j 2,
      Nat.add_assoc (n+2*t) j 1,Nat.add_assoc (2*t) j 1,ih,ih,ih]

theorem ready (k : Nat) (d : Bool) (z : Tape) :
    Blank (stage k d z) k ∧ stage k d z (index k+1)=d ∧
    drop (steps (stage k d z) (wait k)) (index k+2)=z := by
  have e : ∀j<index k+2,stage k d z j=register k d empty j := by
    have h : ∀j<index k+2,Rec.concat (steps (register k d empty) (wait k)) (index k+2) z j=
        steps (register k d empty) (wait k) j := fun _ q => if_pos q
    have g := Rec.equalPasses h (wait k)
    rw [reverse_cancel] at g
    exact g
  refine ⟨fun j h => (e j (by omega)).trans ((set k d empty).1 _ h),
     (e _ (by omega)).trans (set k d empty).2.1,?_⟩
  rw [stage,cancel,Rec.tail]

theorem reset (k l a : Nat) (d : Bool) (z : Tape) :
    ∀ j<index k+2+l, Dial.applyAt source (power k (stride l a)) (stage k d z) j=stage k d z j := by
  have f : ∀j<Dial.pin source k,stage k d z j=false :=
    fun _ q => (ready k d z).1 _ (Nat.le_of_lt q)
  have m := Dial.Wire.restore f (l+2)
  rw [power,stride,←Nat.mul_assoc,←Nat.pow_add]
  induction a with
  | zero => intro j _;rw [Nat.mul_zero];rfl
  | succ a ih =>
    rw [Nat.mul_succ,Nat.add_comm (2^(k+(l+2))*a),Dial.shift]
    intro j hj
    exact (fillLocalMany ih _ _ hj).trans (m j (by unfold index at hj;omega))

theorem transfer (e : index k%2=0) (x : Tape) (n : Nat) (j : Nat) :
    steps x (wait k) (output n k+1+j)=
      steps (drop x (n+13)) (wait k) (index k+2+j) := by
  have g : 2*wait k=index k+2 := by unfold wait tick;omega
  have z := tail x (n+13) (wait k) j
  rw [g] at z
  rwa [show output n k+1+j=n+13+(index k+2)+j by unfold output ray;omega]

def Loaded (x : Tape) (n l : Nat) (b : Bool) (z : Tape) :=
  x n=b ∧ ∀j<l, x (n+1+j)=z j

theorem active (hn : 2≤n) (e : index k%2=0)
    (h : live x n (power k (stride l a)) b) (g : drop x n=load (stage k d z)) :
    Loaded (steps x (delay k (stride l a))) (output n k) l (d ^^ !b) z := by
  have u := openRun hn h g (ready k d z).1
  have p := Lever.transfer hn h g
  have f := reset k l a d z
  have y := u.run.2
  have parity : odd (stride l a)=false := by
    simp [stride,odd,Nat.pow_add,Nat.mul_mod]
  have t := (digits (ready k d z).1 (stride l a)).2.2
  rw [f _ (by omega),(ready k d z).2.1] at t
  rw [(ready k d z).2.1,←t,parity] at y
  rw [delay,steps_add]
  refine ⟨by simpa [wait,output,writes,action] using y,?_⟩
  intro j hj
  rw [transfer e,epoch,p,Machine.Fixed.tickSame f _ _ (by omega)]
  exact congrFun (ready k d z).2.2 j

theorem editedActive (hn : 2≤n) (e : index k%2=0)
    (h : live x n (power k (stride l a)) b) (g : drop x n=load (stage k d z)) (c : Bool) :
    Loaded (steps (RingScan.replace (steps x (epoch k (stride l a))) (n+12) (!c)) (wait k))
      (output n k) l (d ^^ !c) z := by
  have u := ((openRun hn h g (ready k d z).1).marker c).run.2
  have f := reset k l a d z
  have parity : odd (stride l a)=false := by simp [stride,odd,Nat.pow_add,Nat.mul_mod]
  have t := (digits (ready k d z).1 (stride l a)).2.2
  rw [f _ (by omega),(ready k d z).2.1] at t
  rw [(ready k d z).2.1,←t,parity] at u
  refine ⟨by simpa [wait,output,writes,action] using u,?_⟩
  intro j hj
  have free (y : Tape) : drop (RingScan.replace y (n+12) (!c)) (n+13)=drop y (n+13) := by
    funext i
    rw [drop,drop,RingScan.replace,if_neg (by omega)]
  rw [transfer e,free,epoch,Lever.transfer hn h g,Machine.Fixed.tickSame f _ _ (by omega)]
  exact congrFun (ready k d z).2.2 j

/-- When the high digit blocks the write, the marker cannot bypass it at
the same speed or interfere with any of the remaining western data. -/
theorem shield {c : Bool}
    (e : index k%2=0) (u : Contact x n (index k) b true d)
    (v : Contact y n (index k) c true d) (g : drop x (n+13)=drop y (n+13))
    (t j : Nat) :
    steps x (wait k+t) (output n k+2*t+j)=steps y (wait k+t) (output n k+2*t+j) := by
  have eq : drop (steps x (wait k)) (output n k)=drop (steps y (wait k)) (output n k) := by
    funext m
    rw [drop,drop]
    cases m with
    | zero =>
      rw [Nat.add_zero]
      simpa [wait,output,writes,action] using
        u.run.2.trans (show writes (index k) b true d =
            steps y (tick (index k+1)) (ray n (index k)+1) by
          rw [v.run.2]; simp [writes,action])
    | succ m =>
      rw [show output n k+(m+1)=output n k+1+m by omega,transfer e,transfer e,g]
  rw [steps_add,steps_add,tail,tail,eq]

theorem blocked {c : Bool}
    (hn : 2≤n) (e : index k%2=0) (r : odd a=true)
    (h : live x n (power k a) b) (g : drop x n=load (stage k d z))
    (h' : live y n (power k a) c) (g' : drop y n=load (stage k d z))
    (t j : Nat) :
    steps x (delay k a+t) (output n k+2*t+j)=steps y (delay k a+t) (output n k+2*t+j) := by
  have u := openRun hn h g (ready k d z).1
  have v := openRun hn h' g' (ready k d z).1
  rw [r] at u v
  rw [delay,Nat.add_assoc,steps_add x,steps_add y]
  exact shield e u v ((Lever.transfer hn h g).trans (Lever.transfer hn h' g').symm) t j

end Higher.Lever.Repeat

end Rule30.Grid.Revisit.Majority
