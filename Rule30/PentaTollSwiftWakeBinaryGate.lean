import Rule30.PentaTollSwiftWakeBinary

/-!
In the first update, adjacent cells receive the low sum and the
carry from the low operand bits. The high two answers use exactly
the same generated carry. Supplying either value for this single
cell and evolving produces the corresponding full-adder answers.
Only its natural value is used by the ordinary run.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Binary
open Split.Full (carry sum)
set_option Elab.async false
set_option maxHeartbeats 2500000

def block (n : Nat) := 256*n
def cycle (z : Nat) := advance z 256=z

def input (a b d e c : Bool) :=
  let z := update (code a b d e)
  if c=(d && e) then z else z ^^^ 2^5

def Lower (d e : Bool) (z : Nat) :=
  z.testBit 5=(d && e) ∧ z.testBit 4=(d ^^ e)

def Higher (a b c : Bool) (z : Nat) :=
  (advance z 4).testBit 13=carry a b c ∧ (advance z 5).testBit 8=sum a b c

theorem lower (a b d e : Bool) : Lower d e (update (code a b d e)) := by
  unfold Lower
  cases a <;> cases b <;> cases d <;> cases e <;> decide +kernel

theorem higher (a b d e c : Bool) : Higher a b c (input a b d e c) := by
  unfold Higher
  cases a <;> cases b <;> cases d <;> cases e <;> cases c <;> decide +kernel

theorem natural (a b d e : Bool) : input a b d e (d && e)=update (code a b d e) := by
  simp [input]

theorem changed (a b d e : Bool) :
    input a b d e (!(d && e))=update (code a b d e) ^^^ 2^5 := by
  cases d <;> cases e <;> simp [input]

theorem cycleStart (a b d e : Bool) : cycle (code a b d e) := by
  have h : ∀ a b d e : Bool,advance (code a b d e) 256=code a b d e := by decide +kernel
  exact h a b d e

theorem cycleInput (a b d e c : Bool) : cycle (input a b d e c) := by
  have h : ∀ a b d e c : Bool,advance (input a b d e c) 256=input a b d e c :=
    by decide +kernel
  exact h a b d e c

theorem cycle.repeatAt {z : Nat} (h : cycle z) (n t : Nat) :
    advance z (block n+t)=advance z t := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [show block (n+1)+t=256+(block n+t) by unfold block;omega,add,h]
    exact ih

theorem raw (a b d e : Bool) (n : Nat) :
    let x := seed a b d e
    let s := (↑(block n):Int)
    run x (block n+1) (s+7)=(d && e) ∧
    run x (block n+1) (s+8)=(d ^^ e) ∧
    run x (block n+5) (s+3)=carry a b (d && e) ∧
    run x (block n+6) (s+9)=sum a b (d && e) := by
  have p (t k : Nat) (l : k<14) : (advance (code a b d e) t).testBit k=
      run (seed a b d e) (block n+t) (↑(block n)+(11+↑t-↑k:Int)) := by
    have u := (physical a b d e (block n+t)).2 k l
    rw [(cycleStart a b d e).repeatAt n t,
      show 11+↑(block n+t:Nat)-↑k=↑(block n)+(11+↑t-↑k:Int) by omega] at u
    exact u
  have l := lower a b d e
  have h := higher a b d e (d && e)
  rw [natural] at h
  have q : (advance (code a b d e) 1).testBit 5=(d && e) ∧
      (advance (code a b d e) 1).testBit 4=(d ^^ e) ∧
      (advance (code a b d e) 5).testBit 13=carry a b (d && e) ∧
      (advance (code a b d e) 6).testBit 8=sum a b (d && e) := ⟨l.1,l.2,h⟩
  rw [p 1 5 (by decide),p 1 4 (by decide),p 5 13 (by decide),p 6 8 (by decide)] at q
  exact q

theorem arithmetic (a b d e : Bool) (n : Nat) :
    let x := seed a b d e
    let s := (↑(block n):Int)
    4*(run x (block n+5) (s+3)).toNat+2*(run x (block n+6) (s+9)).toNat+
      (run x (block n+1) (s+8)).toNat=(2*a.toNat+d.toNat)+(2*b.toNat+e.toNat) := by
  obtain ⟨_,r,y,z⟩ := raw a b d e n
  dsimp only
  rw [r,y,z]
  cases a <;> cases b <;> cases d <;> cases e <;> decide +kernel

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Binary
