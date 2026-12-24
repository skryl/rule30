import Rule30.BobbinRelayRailTwinStageTurnGatedParityAdder

/-!
The two release phases realign exactly. One bit of a four-cell junction is the carry.
The rest of the western half-line has returned to its stationary checkerboard.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Tape} {p b : Bool} {n : Nat}

def delay (p : Bool) := if p then 18 else 33
def carry (p b : Bool) := !(p || b)

theorem head (a : Ready x n p b) :
    steps x (delay p) (n+41)=false ∧
    steps x (delay p) (n+42)=carry p b ∧
    steps x (delay p) (n+43)=false := by
  refine ⟨?_,?_,?_⟩
  all_goals apply read a (by cases p <;> decide) (by decide)
  all_goals cases p <;> cases b <;> decide +kernel

def chord (v : Nat) := (v % 2^130) >>> 44
def checker (p : Bool) :=
  if p then 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa else 0x155555555555555555555555555555555

theorem mask (p b : Bool) : let s := picture p b (delay p)
    chord s.1=chord (checker true) ∧ chord s.2=chord (checker false) := by
  cases p <;> cases b <;> decide +kernel

theorem look {u v i : Nat} (t : chord u=chord v) (lo : 44≤i) (hi : i<130) :
    u.testBit i=v.testBit i := by
  have a := congrArg (fun z : Nat => z.testBit (i-44)) t
  simp only [chord,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,
    show 44+(i-44)=i by omega,show i-44+44=i by omega,decide_eq_true hi,Bool.true_and] at a
  exact a

theorem tone (p : Bool) : ∀i<130,(checker p).testBit i=stripe p i := by
  have y : ∀i : Fin 130,(checker p).testBit i.val=stripe p i.val := by
    cases p <;> decide +kernel
  exact fun i h => y ⟨i,h⟩

theorem sealed (a : Ready x n p b) :
    tail (drop (steps x (delay p)) n) 44 true := by
  intro i lo
  by_cases hi : i<130
  · apply read a (by cases p <;> decide) hi
    have h := mask p b
    rw [Range.readCell,look h.1 lo hi,look h.2 lo hi,tone _ _ hi,tone _ _ hi]
    exact Prod.ext rfl (switches true i)
  have h := extended a (delay p) i (by unfold delay;split <;> omega)
  rw [show (p ^^ odd (delay p))=true by cases p <;> rfl] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
