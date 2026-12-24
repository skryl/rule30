import Rule30.Period20MemorySignal

/-! The two raw output bits are followed by a conditional toggle on a physical target. The two alternatives share both input positions. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def parity (i : Fin 4) := decide (i.val%2=1)
def upper (i : Fin 4) := decide (2≤i.val)

def flags (x : Row) (i : Fin 4) (go : Bool) : Prop :=
  x 19=(!upper i) ∧ x 20=parity i ∧ x 21=(go && !parity i)

theorem codeBits : ∀i : Fin 4,(code i).testBit 0=upper i ∧ (code i).testBit 3=parity i := by
  decide +kernel

theorem ports {x : Row} {i : Fin 4} (h : appears x i) :
    x 19=upper i ∧ x 22=parity i :=
  ⟨(h 0 (by decide : 0<7)).trans (codeBits i).1,(h 3 (by decide : 3<7)).trans (codeBits i).2⟩

def passed (f : Nat) := (contact f).after 6

theorem taps : ∀j : Fin 8,
    let f := 5*j.val
    let r := passed f
    3≤r.width ∧ r.bits.testBit 0=(!upper (digit f)) ∧
    r.bits.testBit 1=parity (digit f) ∧ r.bits.testBit 2=(!parity (digit f)) ∧
    row (f+6) 19=(!upper (digit f)) ∧ row (f+6) 20=parity (digit f) ∧
    row (f+6) 21=false := by decide +kernel

theorem samples {f : Nat} (h : f%5=0) :
    (3≤(passed f).width ∧ (passed f).bits.testBit 0=(!upper (digit f)) ∧
      (passed f).bits.testBit 1=parity (digit f) ∧ (passed f).bits.testBit 2=(!parity (digit f))) ∧
    flags (row (f+6)) (digit f) false := by
  have g := taps ⟨f%40/5,by omega⟩
  dsimp only at g
  rw [show 5*(f%40/5)=f%40 by omega,
    show passed (f%40)=passed f by simp only [passed,contact,lane,word,Nat.mod_mod],
    show digit (f%40)=digit f by apply Fin.ext;dsimp [digit];omega,
    returns (f%40+6) (f+6) (by omega)] at g
  exact ⟨⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1⟩,g.2.2.2.2⟩

variable (b go : Bool) (k : Nat)

theorem output :
    frame (seed b true k) (15*k+5) 19=upper (answer b k) ∧
      frame (seed b true k) (15*k+5) 22=parity (answer b k) :=
  ports (first b k).1

theorem operands : flags (frame (seed b go k) (15*k+6)) (answer b k) go := by
  have a := (armed b k).arrive.1
  have q := samples a.aligned
  rw [ready] at q
  cases go
  · rw [idle,quiet,←Nat.add_assoc]
    exact q.2
  rw [Ruler.add]
  have e : (passed (phase b+15*k)).atSite (frame (frame (seed b true k) (15*k)) 6) 19 :=
    Block.run a.near 6
  obtain ⟨l,u,v,w⟩ := q.1
  exact ⟨(e 0 (by omega)).trans u,(e 1 (by omega)).trans v,(e 2 (by omega)).trans w⟩

theorem toggle :
    frame (seed b go k) (15*k+7) 19=
      ((!upper (answer b k)) ^^ (parity (answer b k) || go)) := by
  obtain ⟨e,u,v⟩ := operands b go k
  rw [evolve (seed b go k) (15*k+6),e,show (19+1:Int)=20 by rfl,
    show (19+2:Int)=21 by rfl,u,v]
  cases go <;> cases parity (answer b k) <;> rfl

/-- The distance parameter can supply either selector a, independently of b and go.
The target holds !b and toggles if a or go is high. -/
def delay (a : Bool) (n : Nat) := 4*n+3*a.toNat

theorem prepared (a : Bool) (n : Nat) :
    upper (answer b (delay a n))=b ∧ parity (answer b (delay a n))=a := by
  cases a <;> cases b <;> simp [upper,parity,answer,delay] <;> omega

theorem gate (a : Bool) (n : Nat) :
    let k := delay a n
    let x := seed b go k
    let t := 15*k+6
    frame x t 19=(!b) ∧ frame x t 20=a ∧ frame x t 21=(go && !a) ∧
      frame x (t+1) 19=((!b) ^^ (a || go)) := by
  obtain ⟨u,v⟩ := prepared b a n
  have h := operands b go (delay a n)
  have q := toggle b go (delay a n)
  unfold flags at h
  rw [u,v] at h q
  exact ⟨h.1,h.2.1,h.2.2,q⟩

end Rule30.Period20.Memory
