import Rule30.BobbinWheelFields

/-! The current population becomes the third next operand and survives
every further cycle. The other two populations are unaffected by
arbitrary edits at the current fourth cells. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Wheel
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
open Alphabet (Mark Page atom enc)
open Tally (Index total marked clean patch)
set_option Elab.async false


theorem sum (v : Page) (n : Nat) :
    Alphabet.count (rotate v n)=Alphabet.count v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rotate,fixed,ih]

theorem cycle (v : Page) (n : Nat) :
    mass (rotate v (n+1))=ahead (rotate v n) ∧
    mass (rotate v (n+2))=further (rotate v n) ∧
    mass (rotate v (n+3))=mass (rotate v n) := by
  have e := regular (rotate v n)
  have f := regular (rotate v (n+1))
  have g := regular (rotate v (n+2))
  exact ⟨e.1,f.1.trans e.2.1,g.1.trans (f.2.1.trans e.2.2.1)⟩

theorem period (v : Page) (n k : Nat) : mass (rotate v (n+3*k))=mass (rotate v n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,Nat.add_assoc _ _ 3 |>.symm,(cycle _ _).2.2,ih]

theorem width (v : Page) (n : Nat) :
    (rotate v (n+1)).length=(rotate v n).length+mass (rotate v n) :=
  (regular _).2.2.2

theorem growth (v : Page) (n : Nat) :
    (rotate v (n+3)).length=(rotate v n).length+Alphabet.count v := by
  rw [width,width,width,(cycle v n).1,(cycle v n).2.1,←sum v n,count]
  omega

theorem many (v : Page) (n k : Nat) :
    (rotate v (n+3*k)).length=(rotate v n).length+k*Alphabet.count v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,growth,ih,Nat.succ_mul,Nat.add_assoc]

theorem returned {v : Page} {a : Word} (h : a.length=v.length) (k : Nat) :
    let w := update v a
    mass (rotate w (0+3*k))=ahead v ∧
    mass (rotate w (1+3*k))=further v ∧
    mass (rotate w (2+3*k))=total a ∧
    Alphabet.count w=ahead v+further v+total a := by
  obtain ⟨m,n,t,_⟩ := transfer h
  dsimp only
  rw [period,period,period,(cycle _ 0).1,(cycle _ 0).2.1,rotate,count,m,n,t]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem complete (v : Page) (n : Nat) :
    mass (rotate v n)+mass (rotate v (n+1))+mass (rotate v (n+2))=Alphabet.count v := by
  rw [(cycle v n).1,(cycle v n).2.1,←count,sum]


end Rule30.ForwardLoom.Bobbin.Trit.Wheel
