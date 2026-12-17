import Rule30.TrackGraftFront
import Rule30.TrackGraftCausal

/-! The collision has cleared the queue rail after 84 more ticks.
One cell farther east records whether the last Y command was high.
Toggling that command alone removes the positive report. -/
namespace Rule30.TrackGraft
open TrackBrake (digit view Holds)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def scene (b : Bool) (i : Int) : Bool :=
  if i≤-117 then RightMemory.seed false (i+130)
  else if i<84 then decide (i=68)
  else digit (pattern b 3) (i-84)

def Stage (x : Row) (b : Bool) := ∀i : Int,i≤153 → x i=scene b i
def burst (b : Bool) := (pattern b 3 <<< 16) ||| 1

variable {x : Row} {b : Bool}

theorem Stage.ready (h : Stage x b) : RightMemory.Ready x (-130) false := by
  apply RightMemory.start
  · intro n
    rw [h _ (by omega),scene,if_pos (by omega),RightMemory.seed,if_pos (by omega)]
    congr 1
    omega
  intro i l u
  rw [h _ (by omega),scene,if_pos (by omega),RightMemory.seed,if_neg (by omega),
    show (-130:Int)+i+130=i by omega]

theorem Stage.lit (h : Stage x b) : x 87=b := by
  rw [h _ (by decide),scene]
  cases b <;> rfl

theorem Stage.clear (h : Stage x b) (i : Int) (l : -116≤i) (u : i<68) : x i=false := by
  rw [h _ (by omega),scene,if_neg (by omega),if_pos (by omega),decide_eq_false (by omega)]

theorem Stage.loaded (h : Stage x b) (j : Int) (l : -168≤j) (u : j≤85) :
    x (68+j)=digit (burst b) j := by
  rw [h _ (by omega),scene,if_neg (by omega),burst]
  have m : digit ((pattern b 3 <<< 16) ||| 1) j=
      (digit (pattern b 3) (j-16) || decide (j=0)) := by
    rw [show digit (pattern b 3) (j-16)=_ from (TrackBrake.shifted (pattern b 3) 16 j).symm]
    by_cases a : 0≤j
    · rw [digit,digit,if_pos a,if_pos a,Nat.testBit_or,
        show (1:Nat).testBit j.toNat=decide (0=j.toNat) by exact Nat.testBit_two_pow (n:=0)]
      simp [show 0=j.toNat ↔ j=0 by omega,show j.toNat=0 ↔ j=0 by omega]
    rw [digit,digit,if_neg a,if_neg a,decide_eq_false (by omega),Bool.or_false]
  rw [m]
  split
  · simp only [digit,if_neg (show ¬0≤j-16 by omega),Bool.false_or,show 68+j=68 ↔ j=0 by omega]
  rw [show 68+j-84=j-16 by omega,decide_eq_false (by omega),Bool.or_false]

theorem terminal_response (u : Nat) (h : ∀j : Int,-168≤j → j≤85 → x (68+j)=digit u j) :
    run x 84 (-16)=(TrackBrake.iterate u 84 % 2^86).testBit 0 ∧
    run x 84 69=(TrackBrake.iterate u 84 % 2^86).testBit 85 := by
  have l : Holds (digit u) 86 u := fun _ _ => rfl
  have e (n : Nat) (p : n≤85) :
      view x 84 (68+↑n)=(TrackBrake.iterate u 84 % 2^86).testBit n := by
    rw [TrackBrake.cone (y:=digit u) (fun i a r => h i (by omega) (by omega)),
      (l.after 84).read n (by omega)]
  exact ⟨e 0 (by decide),e 85 (by decide)⟩

theorem Stage.endpoints (h : Stage x b) : run x 84 (-16)=true ∧ run x 84 69=b := by
  have q := terminal_response (burst b) h.loaded
  rw [q.1,q.2]
  cases b <;> decide +kernel

theorem Stage.cancel (h : Stage x true) : run (flip x 87) 84 69=false := by
  have l (j : Int) (a : -168≤j) (u : j≤85) :
      flip x 87 (68+j)=digit (burst true ^^^ 2^19) j := by
    rw [flip,h.loaded _ a u,digit,digit,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases s : 0≤j
    · simp only [if_pos s,if_pos s,show 19=j.toNat ↔ 68+j=87 by omega]
      split <;> simp_all
    rw [if_neg s,if_neg s,if_neg (by omega)]
  rw [(terminal_response _ l).2]
  decide +kernel

end Rule30.TrackGraft
