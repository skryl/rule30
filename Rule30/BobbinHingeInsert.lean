import Rule30.BobbinHingePenultimate

/-! A programmable block between arbitrary fixed FIFO words can reset the whole state. Its right neighbor is erased first. Its left neighbor may grow during this period. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Tape State phase scan turns stamp)
open Fifo.Gear.Counter.Coda (raw date)
open Fifo.Gear.Counter.Exit (rounds)
set_option Elab.async false
set_option maxRecDepth 12000

open Fifo (Digit turns)
open Fifo.Action (act below)
open Fifo.Recover (code)

theorem clearRight (p : Digit) (u v : Tape) :
    ∃(n : Nat) (d : State),∀w : Tape,∃s : Tape,
      turns ⟨p,u++s++v⟩ n=⟨d.write,d.ones++w⟩ ∧
      s.length≤60*((n+1)/2)^3+5*w.length := by
  obtain ⟨r,_,a⟩ := Fifo.Recover.erase 0 v
  let h : Tape := 0::r
  have g : below v h=[] := a
  obtain ⟨i,q,b,l⟩ := Fifo.Action.split (xs:=p::act v h) (k:=h.length)
    (by rw [List.length_cons,Fifo.Action.length])
  have t : (act u i).length=h.length := (Fifo.Action.length ..).trans l
  refine ⟨h.length,⟨q,below u i⟩,?_⟩
  intro w
  let s := code (act u i) h w
  have y := Fifo.Recover.realizes (act u i) h w t
  have z : p::act (u++s++v) i=i++[q] := by rw [Fifo.Action.append,Fifo.Action.append,show s=code (act u i) h w from rfl,y.1,b]
  have c := Fifo.Recover.cost (act u i) h w t
  rw [t] at c
  refine ⟨s,?_,c⟩
  rw [←l,Fifo.Scale.closes z,Fifo.Action.below.product,Fifo.Action.below.product,
    Fifo.Action.append,show s=code (act u i) h w from rfl,y.1,y.2,g,List.append_nil]

theorem insert (p : Digit) (u v : Tape) :
    ∃k,∀n : Nat,k≤n → ∀d : State,∃s : Tape,turns ⟨p,u++s++v⟩ n=d := by
  obtain ⟨m,a,h⟩ := clearRight p u v
  refine ⟨m+Fifo.Recover.time a.ones,?_⟩
  intro n g d
  obtain ⟨w,y⟩ := Fifo.Recover.arbitrary a.write a.ones (n-m) (by omega)
  obtain ⟨s,e,_⟩ := h (Fifo.Recover.suffix a.write a.ones w d)
  refine ⟨s,?_⟩
  rw [show n=m+(n-m) by omega,Fifo.turns.add,e]
  exact (y d).1


end Rule30.ForwardLoom.Bobbin.Hinge
