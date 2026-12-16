import Rule30.CompassSirenRetryResult

namespace Rule30.Rotor.Front.Pair.Compass.Siren.Repeat

open Pulse (Word)
open Plan (Target)
open CTS (Program Config initial next)
open Ruler (frame)
open Queue (body launch Panel)
open Retry (scale)

/-- Sample the relevant ray on the clock without the queue prefix.
The calibration depends only on the fixed table and the address. -/
def sample (q : Panel) (j d : Nat) :=
  q.stream (2^j*(5+d)) (q.tap (j+4))

theorem flip (q : Panel) (j d : Nat) :
    sample q j (d+16)= !(sample q j d) := by
  rw [sample,sample,←Nat.add_assoc,Nat.mul_add,←show 2^4=16 from rfl,
      ←Nat.pow_add]
  exact Bool.eq_not_of_ne (q.cell _ _).1

theorem cycle32 (q : Panel) (j d k : Nat) :
    sample q j (d+32*k)=sample q j d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,show d+32*k+32=d+32*k+16+16 by omega,
        flip,flip,Bool.not_not,ih]

theorem agree (q : Panel) (j : Nat) :
    ∃ d<16, sample q j d=sample q j (d+2) := by
  by_cases h : ∃ d<16, sample q j d=sample q j (d+2)
  · exact h
  have f (d : Nat) (l : d<16) : sample q j (d+2)= !(sample q j d) :=
    Bool.eq_not_of_ne fun g => h ⟨d,l,g.symm⟩
  have g (d : Nat) (l : d<14) : sample q j (d+4)=sample q j d := by
    rw [show d+4=d+2+2 from rfl,f (d+2) (by omega),f d (by omega),Bool.not_not]
  have z : sample q j 16=sample q j 0 := by
    exact (g 12 (by decide)).trans ((g 8 (by decide)).trans
      ((g 4 (by decide)).trans (g 0 (by decide))))
  have a : sample q j 16= !(sample q j 0) := flip q j 0
  rw [z] at a
  cases e : sample q j 0 <;> simp [e] at a

def Ready (q : Panel) (j d : Nat) :=
  d<32 ∧ sample q j d=true ∧ sample q j (d+2)=true

theorem tune (q : Panel) (j : Nat) : ∃ d, Ready q j d := by
  obtain ⟨d,l,h⟩ := agree q j
  cases a : sample q j d with
  | true => exact ⟨d,by omega,a,h.symm.trans a⟩
  | false =>
    refine ⟨d+16,by omega,?_,?_⟩
    · rw [flip,a];rfl
    rw [show d+16+2=d+2+16 by omega,flip,←h,a];rfl

def delay (j d k : Nat) := 2^j*(d+32*k)

theorem signal {q : Panel} {j d : Nat} (r : Ready q j d)
    (a : Cell) (u : Word) (k : Nat) :
    q.after (q.deck j (letter a++u)) (delay j d k) (q.tap (j+4))=a.isSome := by
  rw [Queue.Panel.after,Queue.Panel.deck,q.offset,Queue.formula,delay,
      ←Nat.mul_add,Queue.append]
  have t : (letter a).length=4 := by cases a <;> rfl
  rw [t,show 2^(3*4)=4096 from rfl]
  let b := body u
  cases a with
  | none =>
    change q.stream (2^j*(2484+4096*b+1+(d+32*k))) (q.tap (j+4))=false
    rw [show 2484+4096*b+1+(d+32*k)=5+(d+16+32*(77+128*b+k)) by omega]
    exact (cycle32 q j (d+16) _).trans (by rw [flip,r.2.1];rfl)
  | some a =>
    cases a
    · change q.stream (2^j*(2340+4096*b+1+(d+32*k))) (q.tap (j+4))=true
      rw [show 2340+4096*b+1+(d+32*k)=5+(d+32*(73+128*b+k)) by omega]
      exact (cycle32 q j d _).trans r.2.1
    change q.stream (2^j*(2342+4096*b+1+(d+32*k))) (q.tap (j+4))=true
    rw [show 2342+4096*b+1+(d+32*k)=5+(d+2+32*(73+128*b+k)) by omega]
    exact (cycle32 q j (d+2) _).trans r.2.2

end Rule30.Rotor.Front.Pair.Compass.Siren.Repeat
