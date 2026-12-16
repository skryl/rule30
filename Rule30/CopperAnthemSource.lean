import Rule30.CopperQuartetResult

/-! A different two-sweep Weave with the same singleton cycle. Duplicating each input symbol delays the decision by another exact halving pass. -/
namespace Rule30.Copper.Anthem
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Quartet (Grid)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Quartet (adapter mounted shift entry raw reader time moving atSite literal simulation actual strict)
set_option Elab.async false
set_option maxRecDepth 4096

def M : Weave.Machine where
  delta _ _ := true
  out p q b :=
    if p then
      if q then (if b then [true,false] else [false]) else []
    else if q==b then [b] else []

def p := Weave.program M.compile
def nand (x y : Bool) := !(x && y)
def small (x y : Bool) := [x,true,y,false,false]
def R (h : Nat) := 2^h
def block (h : Nat) (b : Bool) := List.replicate (R h) b
def expand (h : Nat) (w : Word) := w.flatMap (block h)
def word (h : Nat) (x y : Bool) := expand h (small x y)
def tape (h : Nat) (x y : Bool) := Weave.input (word h x y)
def root (h : Nat) (x y : Bool) := CTS.initial p (tape h x y)
def now (h : Nat) (x y : Bool) := state p (tape h x y)
def before (h : Nat) := 200*(R h-1)
def K (h n : Nat) := before h+388+240*n
def turns (n : Nat) := 3+6*n

variable (h : Nat) (x y : Bool)
theorem pos : 0<R h := Nat.two_pow_pos _

theorem length (w : Word) : (expand h w).length=R h*w.length := by
  induction w with
  | nil => simp [expand]
  | cons a w ih =>
    rw [expand,List.flatMap_cons,List.length_append,←expand,ih,
      block,List.length_replicate,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem size : (word h x y).length=5*R h := by
  rw [word,length,Nat.mul_comm];rfl

theorem pairs (w : Word) : M.turn (false,expand 1 w)=(false,w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have v : M.turn (false,expand 1 (b::w))=
        let a := M.turn (false,expand 1 w)
        (a.1,b::a.2) := by cases b <;> rfl
    rw [v,ih]

theorem duplicate (n : Nat) (b : Bool) :
    expand 1 (List.replicate n b)=List.replicate (n*2) b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,expand,List.flatMap_cons,←expand,ih,Nat.succ_mul,
      List.replicate_succ (n:=n*2+1),List.replicate_succ (n:=n*2)]
    rfl

theorem double (w : Word) : expand (h+1) w=expand 1 (expand h w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have v (e : Nat) : expand e (b::w)=block e b++expand e w := List.flatMap_cons
    have append (a u : Word) : expand 1 (a++u)=expand 1 a++expand 1 u := List.flatMap_append
    rw [v,v h,ih,append,block,block,duplicate,R,Nat.pow_succ]
    rfl

theorem halve : M.turn (false,word (h+1) x y)=(false,word h x y) := by
  rw [word,double,pairs];rfl

theorem script (w : Word) :
    (Weave.middle (Weave.stream M.compile (false,w))).length=12*w.length := by
  change (Weave.middle (w.flatMap (M.route false))).length=_
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.flatMap_cons,Weave.middle,List.flatMap_append,List.length_append,
      ←Weave.middle,←Weave.middle,ih,List.length_cons,Nat.mul_succ,Nat.add_comm _ 12]
    cases b <;> rfl

theorem reduce : iterateSource CTS.next (root (h+1) x y) (200*R h)=root h x y := by
  have d : Weave.cost M.compile (false,word (h+1) x y)=200*R h := by
    rw [Weave.cost,script]
    dsimp only
    rw [size,R,Nat.pow_succ]
    unfold R
    omega
  change iterateSource CTS.next (Weave.start M.compile (false,word (h+1) x y)) _=_
  rw [←d,Weave.step,Weave.Machine.exactly,halve]
  rfl

def initial (x y : Bool) := Weave.start M.compile (false,small x y)
theorem preparation :
    iterateSource CTS.next (root h x y) (before h)=initial x y := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have a : before (h+1)=200*R h+before h := by
      have := pos h
      unfold before R at *
      rw [Nat.pow_succ]
      omega
    rw [a,plus,reduce,ih]

end Rule30.Copper.Anthem
