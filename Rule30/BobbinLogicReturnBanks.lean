import Rule30.BobbinLogicReturnPaths

/-! Two independent unary registers on one five-rule queue. Read either
register, preserve the other and dispatch all three pieces of the next
program in the same fifty sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack
open Drift (Sends)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

structure Banks where
  front : Tape
  center : Tape
  back : Tape
deriving Repr

def body (a : Banks) (x y : Nat) :=
  a.front ++ ticks 0 x ++ a.center ++ ticks 0 y ++ a.back

def run (a : Banks) (x y : Nat) : State := ⟨0,body a x y⟩

def readLeft (a c : Banks) : Banks :=
  ⟨edge caller operand west east a.front c.front,
   edge reply (spare false) west toStandby a.center c.center,
   edge (spare false) reply fromStandby fromMode a.back c.back⟩

def readRight (a c : Banks) : Banks :=
  ⟨edge caller (spare true) west toStandby a.front c.front,
   edge (spare true) operand fromStandby east a.center c.center,
   edge reply reply west fromMode a.back c.back⟩

theorem selectedLeft (a c : Banks) (b : Bool) (x y : Nat) :
    Sends (caller.trace b) (body (readLeft a c) (5*x+b.toNat) y)
      (reply.trace b) (body (if b then c else a) x y) := by
  have f := link (s:=caller) (t:=operand) a.front c.front b
    (enter b) (leave b) rfl (by cases b <;> rfl)
  have g := link (s:=reply) (t:=spare false) a.center c.center b
    (enter b) (park b) rfl (by cases b <;> rfl)
  have h := link (s:=spare false) (t:=reply) a.back c.back b
    (resume b) (rewind b) rfl (by cases b <;> rfl)
  have j := (((f.join (active b x)).join g).join (passive false b y)).join h
  cases b <;> exact j

theorem selectedRight (a c : Banks) (b : Bool) (x y : Nat) :
    Sends (caller.trace b) (body (readRight a c) x (5*y+b.toNat))
      (reply.trace b) (body (if b then c else a) x y) := by
  have f := link (s:=caller) (t:=spare true) a.front c.front b
    (enter b) (park b) rfl (by cases b <;> rfl)
  have g := link (s:=spare true) (t:=operand) a.center c.center b
    (resume b) (leave b) rfl (by cases b <;> rfl)
  have h := link (s:=reply) (t:=reply) a.back c.back b
    (enter b) (rewind b) rfl (by cases b <;> rfl)
  have j := (((f.join (passive true b x)).join g).join (active b y)).join h
  cases b <;> exact j

theorem fifty {u v : Tape} {b : Bool}
    (h : Sends (caller.trace b) u (reply.trace b) v) :
    turns ⟨0,u⟩ 50=⟨0,v⟩ := by
  have r := Scale.closes (p:=0) (q:=0) (i:=caller.trace b) (a:=u)
    (by rw [h.1,closed])
  rw [h.2,show (caller.trace b).length=50 by cases b <;> rfl] at r
  exact r

theorem leftDigit (a c : Banks) (b : Bool) (x y : Nat) :
    turns (run (readLeft a c) (5*x+b.toNat) y) 50=run (if b then c else a) x y :=
  fifty (selectedLeft a c b x y)

theorem rightDigit (a c : Banks) (b : Bool) (x y : Nat) :
    turns (run (readRight a c) x (5*y+b.toNat)) 50=run (if b then c else a) x y :=
  fifty (selectedRight a c b x y)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack
