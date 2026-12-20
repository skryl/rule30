import Rule30.GridDelayReceiver
import Rule30.GridWireBeat
import Rule30.GridRevisitWrite
import Rule30.GridFeedbackTransfer

/-!
Fifty-six conditional writes on a uniform clock. Only site -76 differs
between two initial rows with the same periodic tails. Every other
operand in each five-cell window is the same on both inputs.
-/
namespace Rule30.Grid.Revisit.Demo
open HiddenTile (Strip)
open DelayWord.Receiver (cone evolved)
open Wire.Beat (clock)

/-- Packed sites -1022 through 1024, westernmost at bit zero. -/
def base : Nat := 0x10204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204297ef44038973b4d0e204081020408102b709f520f2832905ca11a240ca012d0a5d206482a204f11542476312f108e1211a910706c3105842af032608d920db812405b01b174d6c03f70c3424ee8281004b1024436507e10a4d22c8823a0541106b425303de0eff2420853b057614c943af03e0082a26bc984e041f15f142f4

def packed (hold : Bool) := if hold then base ^^^ 2^946 else base
def seed (hold : Bool) : Row := fun j =>
  if -1022≤j ∧ j≤1024 then (packed hold).testBit (j+1022).toNat else clock 0 j

/-- The bits of RULE 30 in chronological order, high bit of each byte first. -/
def message (i : Nat) := (0xccc04a232aa4a:Nat).testBit i
def time (i : Nat) := 141+16*i
def goal (hold d : Bool) := (if hold then 0 else 16)+(if d then 0 else 7)

set_option exponentiation.threshold 1024 in
theorem one (j : Int) : seed true j=if j= -76 then !seed false j else seed false j := by
  rw [seed,seed]
  split
  · rw [show packed true=base ^^^ 2^946 from rfl,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases b : j= -76
    · subst j
      simp [packed]
    simp [b,show 946≠(j+1022).toNat by omega,packed]
  rw [if_neg (by omega)]

theorem literal (hold : Bool) : Strip (seed hold) (-1022) 2047 (packed hold) := by
  intro i l
  rw [seed,if_pos (by omega),show (-1022+↑i+1022:Int).toNat=i by omega]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem check : ∀ b : Bool, ∀ i : Fin 56,
    (evolved (time i.val) (packed b) >>> (880-16*i.val)) % 32=goal b (message i.val) :=
  by decide +kernel

theorem window (b : Bool) {i : Nat} (l : i<56) :
    Strip (run (seed b) (time i)) (-1) 5 (goal b (message i)) := by
  intro k p
  have a := cone (literal b) (time i) (880-16*i+k) (by unfold time;omega)
  have e := check b ⟨i,l⟩
  change (evolved (time i) (packed b) >>> (880-16*i))%2^5=goal b (message i) at e
  rw [Ruler.frame,show (-1022:Int)+↑(880-16*i+k:Nat)+↑(time i)= -1+↑k by unfold time;omega] at a
  rw [a,←e,Nat.testBit_mod_two_pow,decide_eq_true p,Bool.true_and,Nat.testBit_shiftRight]

theorem cells {x : Row} {b d : Bool} (w : Strip x (-1) 5 (goal b d)) :
    x (-1)= !d ∧ x 0= !d ∧ x 1= !d ∧ x 2=false ∧ x 3= !b := by
  have e : ∀ b d : Bool,
      (goal b d).testBit 0= !d ∧ (goal b d).testBit 1= !d ∧
      (goal b d).testBit 2= !d ∧ (goal b d).testBit 3=false ∧ (goal b d).testBit 4= !b :=
    by decide
  obtain ⟨a,g,f,h,i⟩ := e b d
  exact ⟨(w 0 (by decide)).trans a,(w 1 (by decide)).trans g,
    (w 2 (by decide)).trans f,(w 3 (by decide)).trans h,(w 4 (by decide)).trans i⟩

theorem gate {x : Row} {b d : Bool} (w : Strip x (-1) 5 (goal b d)) :
    step x 2=(d ^^ b) ∧ run x 2 1=(d ^^ b) ∧
    (Logic.twoLink x ↔ b=false) ∧ (b=false → Logic.twoLink (run x 2)) := by
  obtain ⟨a,g,f,h,i⟩ := cells w
  change (x 1 ^^ (x 2 || x 3))=_ ∧ _
  rw [Logic.two_local,Logic.exact_test,Logic.awake,Logic.source,f,h,i,g,a]
  refine ⟨?_,?_,?_,?_⟩
  · cases d <;> cases b <;> decide
  · cases d <;> cases b <;> decide
  · simp
  intro e
  rw [Logic.exact_test,Logic.awake,Feedback.lateral,g,h,i,f,e]
  cases d <;> simp

theorem writes (b : Bool) {i : Nat} (l : i<56) :
    let x := run (seed b)
    let t := time i
    x t 1= !message i ∧ x t 3= !b ∧
      x (t+1) 2=(message i ^^ b) ∧ x (t+2) 1=(message i ^^ b) ∧
      (Logic.twoLink (x t) ↔ b=false) ∧ (b=false → Logic.twoLink (x (t+2))) := by
  obtain ⟨_,_,a,_,d⟩ := cells (window b l)
  obtain ⟨r,f,g,h⟩ := gate (window b l)
  dsimp only
  rw [run_add _ (time i) 2]
  exact ⟨a,d,r,f,g,h⟩

theorem use_again {i : Nat} (l : i<56) :
    let x := run (seed false)
    let t := time i
    x (t+4) 1=(message i ^^ Logic.source (x (t+2))) ∧
      run (DelayWord.replace (x (t+2)) 1 (!message i)) 2 1= !x (t+4) 1 := by
  obtain ⟨_,_,_,d,_,a⟩ := writes false l
  rw [Bool.xor_false] at d
  have h := a rfl
  have g := (Logic.exact_test _).mp h
  dsimp only
  rw [show time i+4=time i+2+2 from rfl,run_add _ (time i+2) 2,←d]
  exact ⟨(Logic.carry_two _ g).1,h⟩

end Rule30.Grid.Revisit.Demo
