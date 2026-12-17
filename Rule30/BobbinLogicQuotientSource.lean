import Rule30.BobbinLogicQuotientArray
import Rule30.ForwardLoomBobbinPop
import Rule30.ForwardLoomBobbinSpoolInput

/-! On the ordinary binary source, at most three zeros precede the
selected high on the final sweep. Its actual appendant is generated. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quotient
open HiddenTile.Ivy.Fifo (line Word)
set_option Elab.async false

def program (k m : Nat) (f : Words) := Spool.input (array k m f).ones

theorem raw (k m i : Nat) (f : Words) :
    Spool.tape (program k m f) i=turns (array k m f) i :=
  Spool.launch _ _

theorem readyAt (k n : Nat) (f : Words) :
    Spool.tape (program k (5^k*n) f) (9*k+9) = poised k n f := by
  rw [raw,generate]

theorem prefixAt (k n : Nat) (f : Words) :
    ∃t,(Spool.tape (program k (5^k*n) f) (9*k+11)).ones = tip (select k n) ++ t := by
  rw [raw,show 9*k+11=9*k+9+2 by omega,turns.add,generate]
  change ∃t,(turn (turn (poised k n f))).ones=_
  rw [routeData,result,print]
  exact (contact (select k n) n (layout (origin k) f)).2

def lead (q : Digit) := (bump q).val

private theorem opening (q : Digit) :
    lead q≤3 ∧ ∃y,children (tip q) = zeros (lead q) ++ true::y := by
  have e : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 := by decide +revert
  rcases e with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide,_,rfl⟩

theorem literal (k n : Nat) (f : Words) :
    let x := program k (5^k*n) f
    let t := stamp x (9*k+14)
    let a := lead (select k n)
    let d := phase (f (phase n))
    a≤3 ∧ ∃y, line source x t=zeros a ++ true::y ∧
      phase (t+a)=d ∧ line source x (t+a)=true::y ∧
      line source x (t+a+1)=y ++ birth d := by
  let x := program k (5^k*n) f
  let t := stamp x (9*k+14)
  let a := lead (select k n)
  obtain ⟨u,g⟩ := prefixAt k n f
  obtain ⟨b,y,e⟩ := opening (select k n)
  have h : line source x t = zeros a ++ true::(y++children u) := by
    change line source x (stamp x ((9*k+13)+1))=_
    rw [stamp,produced,show 9*k+13=2+(9*k+11) by omega]
    change children (Spool.tape x (9*k+11)).ones=_
    rw [show (Spool.tape x (9*k+11)).ones=_ from g,children,List.flatMap_append,←children,e,
      List.append_assoc]
    rfl
  have r := Fifo.advance h
  have p : (Fifo.read x t).ones.head?=some (phase (f (phase n))) := by
    unfold t
    rw [show 9*k+14=2+(9*k+12) by omega]
    change (Spool.tape (program k (5^k*n) f) (9*k+12)).ones.head?=_
    rw [raw,access]
  rw [r.1,List.head?_cons,Option.some.injEq] at p
  have d := sweep (w:=x) (t:=t) h
  rw [show (zeros a).length=a by rw [zeros,copies.length,List.length_singleton,Nat.one_mul]] at d
  have z : (scan (phase t) (zeros a)).ones=[] := by
    have i := skip a t []
    rw [List.append_nil] at i
    rw [i];rfl
  rw [z,show children []=[] by rfl,List.append_nil] at d
  exact ⟨b,_,h,p,d,by rw [←p];exact r.2.1⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Quotient
