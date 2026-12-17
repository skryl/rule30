import Rule30.GridWireRelay

/-!
Two more literal cells follow the Peres input. Looking at the six
cells every 28 ticks gives a reversible update with a nonlinear write
to the last cell. The next turn uses the new control cells.
-/
namespace Rule30.Grid.Wire.Five
open Register (Four above)
open Peres (Data initial)

structure Tape where
  p : Data
  e : Bool
  f : Bool
deriving DecidableEq, Repr

def turn (x : Tape) : Tape :=
  let p := x.p
  ⟨⟨!p.b,!(p.b ^^ p.c),p.b ^^ p.c ^^ p.d⟩,p.d ^^ x.e,x.f ^^ (!p.b && !p.d)⟩

def turns (x : Tape) : Nat → Tape
  | 0 => x
  | n+1 => turn (turns x n)

def adjust (x : Tape) (m : Nat) : Tape := {x with e := x.e ^^ decide (m%2=1)}

theorem four (x : Tape) : turns x 4={x with e := !x.e} := by
  have g : ∀ b c d e f,
      let z : Tape := ⟨⟨b,c,d⟩,e,f⟩
      turns z 4={z with e := !z.e} := by decide
  exact g x.p.b x.p.c x.p.d x.e x.f

theorem phase (x : Tape) (m : Nat) : turns x (4*m)=adjust x m := by
  induction m with
  | zero => simp [turns,adjust]
  | succ m ih =>
    rw [Nat.mul_succ,show turns x (4*m+4)=turns (turns x (4*m)) 4 from rfl,ih,four]
    have q : decide ((m+1)%2=1)= !decide (m%2=1) := by
      by_cases d : m%2=1
      · simp [d,show (m+1)%2≠1 by omega]
      simp [d,show (m+1)%2=1 by omega]
    simp [adjust,q]

structure Six where
  field : Four
  e : Bool
  f : Bool
deriving DecidableEq, Repr

def read (x : Row) (i : Int) : Six := ⟨Register.read x i,x (i-4),x (i-5)⟩
def encode (a : Tape) : Six := ⟨initial a.p,a.e,a.f⟩

def tick (s : Six) (t : Nat) : Six :=
  ⟨Register.tick s.field t,localRule s.e s.field.c s.field.b,localRule s.f s.e s.field.c⟩

def drive (s : Six) (t : Nat) : Nat → Six
  | 0 => s
  | n+1 => tick (drive s t n) (t+n)

theorem update {x : Row} {i : Int} {t : Nat} (h : above x i t)
    (e : (i-↑t)%7=2) : read (step x) (i+1)=tick (read x i) t := by
  rw [read,Register.update h e]
  simp only [tick,read,Register.read,step,show i+1-4=i-3 by omega,
    show i+1-5=i-4 by omega,show i-3-1=i-4 by omega,show i-3+1=i-2 by omega,
    show i-4-1=i-5 by omega,show i-4+1=i-3 by omega]

theorem transfer {x : Row} {i : Int} {t : Nat} (h : above x i t)
    (e : (i-↑t)%7=2) (n : Nat) :
    read (run x n) (i+↑n)=drive (read x i) t n := by
  induction n with
  | zero => simp [run,drive]
  | succ n ih =>
    rw [run,drive,Int.natCast_succ,←Int.add_assoc,update (Register.kept h _) (by omega),ih]

theorem shift (s : Six) (m t n : Nat) :
    drive s (28*m+t) n=drive s t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [drive,drive,ih,tick,tick,Register.tick,Register.tick,
      show (28*m+t+n)%4=(t+n)%4 by omega,
      show (28*m+t+n+3)%7=(t+n+3)%7 by omega,show (28*m+t+n+4)%7=(t+n+4)%7 by omega]

def result (a : Tape) :=
  let p := a.p
  a.f ^^ (p.d && !p.b && !p.c) ^^ (a.e && (p.d ^^ (!p.b && p.c)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem table (a : Tape) :
    drive (encode a) 0 28=encode (turn a) ∧
      (drive (encode a) 0 10).e= !(a.p.c ^^ a.p.d ^^ a.e) ∧
      (drive (encode a) 0 11).f=result a := by
  have g : ∀ b c d e f,
      let x : Tape := ⟨⟨b,c,d⟩,e,f⟩
      drive (encode x) 0 28=encode (turn x) ∧
        (drive (encode x) 0 10).e= !(c ^^ d ^^ e) ∧
        (drive (encode x) 0 11).f=result x := by decide +kernel
  exact g a.p.b a.p.c a.p.d a.e a.f

theorem rounds (a : Tape) (m t : Nat) :
    drive (encode a) 0 (28*m+t)=drive (encode (turns a m)) 0 t := by
  induction m generalizing t with
  | zero => simp [turns]
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_assoc,ih,turns]
    have f (x : Six) (n : Nat) : drive x 0 (28+n)=drive (drive x 0 28) 28 n := by
      induction n with
      | zero => rfl
      | succ n nh => rw [←Nat.add_assoc,drive,nh,Nat.zero_add];rfl
    rw [f,(table _).1]
    exact shift _ 1 0 _

end Rule30.Grid.Wire.Five
