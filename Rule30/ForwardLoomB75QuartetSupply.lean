import Rule30.ForwardLoomB75QuartetTurn

namespace Rule30.ForwardLoom.B75.Quartet
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Strike (pin pack quiet alarm)

def timer (i : Nat) := mode (524288*i)
def iter (i : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => block (timer i) (iter (i+1) k)
def stock (i : Nat) : Row := fun j =>
  if j<0 then iter i ((-j).toNat/524288+1) j else false

theorem timerPeriod (i : Nat) : timer (i+35)=timer i := by
  have a : 524288*(i+35)%35=524288*i%35 := by omega
  rw [timer,timer,mode,mode,a]

theorem stockPeriod (i : Nat) : stock (i+35)=stock i := by
  have e (k i : Nat) : iter (i+35) k=iter i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [iter,iter,timerPeriod,show i+35+1=i+1+35 by omega,ih]
  funext j
  rw [stock,stock,e]

theorem stable (i u v : Nat) (j : Int) (l : j<0)
    (a : -j≤524288*↑u) (b : -j≤524288*↑v) :
    iter i u j=iter i v j := by
  induction u generalizing i v j with
  | zero => omega
  | succ u ih =>
    cases v with
    | zero => omega
    | succ v =>
      rw [iter,iter]
      apply blockSame _ l
      intro k p q
      exact ih _ _ k q (by omega) (by omega)

theorem fixed (i : Nat) : LeftEq (stock i) (block (timer i) (stock (i+1))) := by
  intro j h
  rw [stock,if_pos h,iter]
  apply blockSame _ h
  intro k l q
  rw [stock,if_pos q]
  exact stable _ _ _ _ q (by omega) (by omega)

def Base (x : Row) (i : Nat) (m : Label) := Held x (stock i) (packet m)
def Ready (x : Row) (i : Nat) (m : Label) :=
  Begins x (pack (rest (timer i)) (stock (i+1))) (timer i) m

variable {x : Row} {m : Label} {i : Nat}

theorem Base.contact (g : Base x i m) : Ready (run x 19) i m :=
  Quartet.contact (y:=payload (timer i) (pack (rest (timer i)) (stock (i+1)))) (m:=m)
    ⟨g.base.trans (fixed i),g.word⟩

theorem Ready.exec (g : Ready x i m) (b : Bool) :
    Strike.Region (pin x b) 524269 (report (timer i) m b) ∧
      Base (run (pin x b) 524269) (i+1) (next (timer i) m b) :=
  Quartet.turn (y:=stock (i+1)) (m:=m) (v:=timer i) g b

theorem Ready.step (g : Ready x i m) (b : Bool) :
    Ready (run (pin x b) 524288) (i+1) (next (timer i) m b) := by
  have e := (g.exec b).2.contact
  rw [←run_add] at e
  exact e

theorem Ready.blank (g : Ready x i m) : quiet x := by
  have e := (g.exec false).1.blank
  rw [Contact.quiet g] at e
  exact e

theorem Ready.allTicks (g : Ready x i m) (b : Bool) (t : Nat) (h : t<524288) :
    alarm.fires (run (pin x b) t) ↔ t=959 ∧ report (timer i) m b :=
  (g.exec b).1.decode (g.step b).blank h

theorem Base.pass (g : Base x i m) : Base (run x 524288) (i+1) m := by
  have a := (g.contact.exec false).2
  rw [Contact.quiet g.contact,←run_add] at a
  exact a

theorem Base.after (g : Base x 0 m) (k : Nat) : Base (run x (524288*k)) k m := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact ih.pass

theorem Base.early (g : Base x i m) {t : Nat} (h : t<19) : ¬alarm.fires (run x t) :=
  fun a => Strike.stop (s:=19) g.contact.blank (Strike.confirms a) (by omega) (by omega)

end Rule30.ForwardLoom.B75.Quartet
