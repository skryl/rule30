import Rule30.CompassBellCrestDialBase

/-!
The finite right word can have any data above its register. A hit
has its first ordinary report at tick 301 of the test. When a
comparison is present both operands and their XOR are visible.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
open Watched (Locked alarm)
open Watched.Control (input probe Gap First)
open Watched.Control.Store (Held)

variable {u : Stream} {d w : Nat}

def finite (u : Stream) (w : Nat) := input (plan u) w

private theorem pass (u : Stream) {z : Bool × Bool} (h : Locked w) (e : z.1=z.2) :
    ∃ y,Held y false ∧ Gap (finite (z::u) w) 400 (finite u y) :=
  Aperture.Digits.Xor.pass (bundle z) (plan u) h (Nat.le_refl 4) e

theorem after (h : Held w false) (l : Live u d) :
    (run (finite u w) (400*d)) 2=false ∧
      ∀ t<400*d,¬alarm.fires (run (finite u w) t) := by
  induction u generalizing w d with
  | nil => exact tail h d
  | cons z u ih =>
    cases d with
    | zero =>
      exact ⟨(Watched.Control.operand (plan (z::u)) w 0).trans h.value,by intro t e;omega⟩
    | succ d =>
      have a := (peel z u d).mp l
      obtain ⟨y,b,g⟩ := pass u h.lock a.1
      obtain ⟨r,s⟩ := ih b a.2
      rw [Nat.mul_succ,Nat.add_comm,run_add,g.eq]
      exact ⟨r,(g.trans (⟨rfl,s⟩ : Gap _ (400*d) _)).silent⟩

theorem clock (h : Held w true) (v : u≠[]) (l : Live u d) :
    (run (finite u w) (400*d)) 2=decide (d=0) ∧
      ∀ t<400*d,¬alarm.fires (run (finite u w) t) := by
  cases d with
  | zero => exact ⟨(Watched.Control.operand (plan u) w 0).trans h.value,by intro t e;omega⟩
  | succ d =>
    cases u with
    | nil => contradiction
    | cons z u =>
      have a := (peel z u d).mp l
      obtain ⟨y,b,g⟩ := pass u h.lock a.1
      obtain ⟨r,s⟩ := after b a.2
      rw [Nat.mul_succ,Nat.add_comm,run_add,g.eq]
      exact ⟨r,(g.trans (⟨rfl,s⟩ : Gap _ (400*d) _)).silent⟩

theorem fires (h : Locked w) (f : Fault u d) : First (finite u w) (400*d+301) := by
  induction u generalizing w d with
  | nil => exact False.elim (f.2 (by simp [Equal,test]))
  | cons z u ih =>
    cases d with
    | zero => exact Aperture.Digits.Xor.fire (bundle z) (plan u) h (Nat.le_refl 4) f.2
    | succ d =>
      have a := (peel z u d).mp f.1
      obtain ⟨y,b,g⟩ := pass u h a.1
      rw [show 400*(d+1)+301=400+(400*d+301) by omega]
      exact g.completes (ih b.lock ⟨a.2,f.2⟩)

def delay (z : Bool × Bool) := Aperture.Digits.Xor.meet (bundle z)

theorem inputs (h : Locked w) (l : Live u d) (m : d<u.length) :
    let x := run (finite u w) (400*d+delay (test u d))
    x (-1)=(test u d).2 ∧ x 2=(test u d).1 ∧
      run (finite u w) (400*d+300) 2=((test u d).1 ^^ (test u d).2) := by
  induction u generalizing w d with
  | nil => contradiction
  | cons z u ih =>
    cases d with
    | zero =>
      have g := Aperture.Digits.Xor.together (bundle z) (plan u) h
      obtain ⟨_,b,r⟩ := Aperture.Digits.Xor.evaluated (bundle z) (plan u) h (Nat.le_refl 4)
      simp only [test,List.getElem?_cons_zero,Option.getD_some,finite,plan,
        List.map_cons,Aperture.Digits.Xor.program,Nat.mul_zero,Nat.zero_add,delay]
      have m := r.eq
      rw [show 100*((bundle z).pad-1)=300 from rfl] at m
      unfold plan at m g
      rw [m]
      exact ⟨g.1,g.2,Watched.Control.Store.stored _ b⟩
    | succ d =>
      have a := (peel z u d).mp l
      obtain ⟨y,b,g⟩ := pass u h a.1
      dsimp only
      simp only [Nat.mul_succ,Nat.add_comm _ 400,Nat.add_assoc,run_add,g.eq]
      have e := ih b.lock a.2 (by simpa using m)
      simp only [run_add] at e
      exact e

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
