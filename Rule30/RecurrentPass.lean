import Rule30.RecurrentRun

/-!
One finite prefix check can certify a long preparation or
resynchronization interval. The left control tape beyond the finite
prefix is justified by the same infinite recurrence after every step.
-/
namespace Rule30.Recurrent
open Rule30.Packet Plan.Packed Routing Routing.Op Stride

def prepared (k n a : Nat) (s : Phase) (plan : List Bool) :=
  (elapsed plan == 13*k) &&
  checkSteps (word s) 102 (19*k+n) (join 1 (19*k) (prior k) a) plan

theorem pass {x : Row} {k n a : Nat} {s : Phase} {plan : List Bool}
    (h : LeftEq x ground) (input : Has x 0 n a) (room : 19*k ≤ 12574)
    (cert : prepared k n a s plan = true) : Ready (frame x k) s := by
  rw [prepared,Bool.and_eq_true,beq_iff_eq] at cert
  have body : Has x (-19*(k:Int)+↑(19*k)) n a := by
    rw [show -19*(k:Int)+↑(19*k)=0 by omega]
    exact input
  have e := sound ((before h k room).append body) cert.2
  rw [cert.1] at e
  refine ⟨field h k,?_⟩
  intro i hi
  rw [e i hi,frame]
  congr 1
  omega

/-- Blank right continuation and the same left control tape for all inputs. -/
def seed (n a : Nat) : Row := fun i =>
  if i < 0 then ground i else if i < n then a.testBit i.toNat else false

theorem seed_left (n a : Nat) : LeftEq (seed n a) ground := fun _ hi => if_pos hi

theorem seed_word (n a : Nat) : Has (seed n a) 0 n a := by
  intro i hi
  rw [seed,if_neg (by omega),if_pos (by omega)]
  simp

theorem seed_right (n a : Nat) (i : Int) (hi : n ≤ i) : seed n a i = false := by
  rw [seed,if_neg (by omega),if_neg (by omega)]

theorem loaded (s : Phase) : Ready (seed 102 (word s)) s :=
  ⟨seed_left _ _,seed_word _ _⟩

end Rule30.Recurrent
