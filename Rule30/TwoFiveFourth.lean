import Rule30.TwoFiveTripleDigit

/-!
Four debits from one literal. The low two positions and all higher
positions have separate gates. Each gate admits all five packet
states and both data values, and has exactly five commands.
-/
namespace Rule30.Two.Feedback.Five.Fourth
open Recurrent Control Rule30.Packet Routing.Op
open Rule30.Plan.Packed (join)
open PairLatch (value terminal)
open Tandem (take subtract)
set_option Elab.async false

abbrev Stage := Fin 3
def advance (p : Stage) : Stage := if p=0 then 1 else 2

def pre (p : Stage) := [456135,160917,136047][p.val]!
def key (p : Stage) := [442164,425755,485865][p.val]!
def literal (p : Stage) (d : Bool) :=
  [143365,52369,81290][p.val]!+262144*(d ^^ decide (p=0)).toNat
def codes (p : Stage) (d : Bool) := [pre p,key p,literal p d,140453,140453]

def response (p : Stage) (d : Bool) (s : State) : State :=
  [2,4,4,0,0,2,3,2,4,1,0,4,1,3,3,4,4,2,4,0,1,0,4,3,2,3,3,3,3,3][10*p.val+5*d.toNat+s.val]!
private def plans (p : Stage) (d : Bool) (s : State) : Dense.Steps :=
  [[(10,"33313"),(13,"33313"),(15,"13333"),(18,"31333"),(16,"13333")],
   [(10,"13333"),(10,"13333"),(12,"13333"),(12,"33133"),(11,"33331")],
   [(9,"33331"),(12,"33331"),(13,"13333"),(12,"13333"),(11,"33331")],
   [(8,"13333"),(9,"33313"),(10,"13333"),(8,"13333"),(10,"31333")],
   [(12,"31333"),(12,"33313"),(13,"13333"),(16,"33313"),(18,"33133")],
   [(10,"33313"),(13,"33313"),(16,"13333"),(15,"13333"),(14,"13333")],
   [(10,"13333"),(10,"13333"),(11,"13333"),(10,"13333"),(8,"13333")],
   [(9,"33331"),(12,"33331"),(11,"1313311"),(11,"13333"),(12,"13333")],
   [(8,"13333"),(9,"33313"),(8,"13333"),(8,"13333"),(8,"13333")],
   [(12,"31333"),(12,"33313"),(12,"13333"),(14,"13333"),(16,"13333")],
   [(7,"33331"),(7,"31333"),(8,"13333"),(8,"13333"),(10,"31333")],
   [(8,"1133113"),(10,"13333"),(9,"1131133"),(8,"13333"),(8,"13333")],
   [(7,"13333"),(9,"33331"),(9,"33331"),(11,"33313"),(10,"13333")],
   [(9,"13333"),(10,"13333"),(12,"13333"),(11,"13333"),(11,"13333")],
   [(11,"31333"),(7,"13333"),(7,"13333"),(7,"13333"),(8,"13333")],
   [(7,"33331"),(7,"31333"),(8,"13333"),(8,"13333"),(8,"13333")],
   [(8,"1133113"),(10,"13333"),(9,"1131331"),(11,"13333"),(11,"33331")],
   [(7,"13333"),(9,"33331"),(10,"13333"),(10,"31333"),(10,"33133")],
   [(9,"13333"),(10,"13333"),(11,"13333"),(11,"13333"),(11,"33331")],
   [(11,"31333"),(7,"13333"),(8,"13333"),(8,"13333"),(10,"31333")],
   [(9,"33331"),(11,"31333"),(11,"13333"),(10,"31333"),(11,"13333")],
   [(8,"1133311"),(10,"33313"),(10,"31333"),(11,"13333"),(13,"13333")],
   [(8,"13333"),(10,"13333"),(11,"13333"),(8,"13333"),(8,"13333")],
   [(8,"13333"),(9,"13333"),(8,"33133"),(12,"33133"),(12,"33133")],
   [(10,"33331"),(10,"13333"),(12,"13333"),(10,"13333"),(12,"13333")],
   [(9,"33331"),(11,"31333"),(12,"13333"),(14,"13333"),(11,"13333")],
   [(8,"1133311"),(10,"33313"),(11,"31333"),(13,"13333"),(12,"13333")],
   [(8,"13333"),(10,"13333"),(10,"13333"),(11,"13333"),(11,"13333")],
   [(8,"13333"),(9,"13333"),(11,"33331"),(12,"13333"),(11,"13333")],
   [(10,"33331"),(10,"13333"),(10,"13333"),(11,"13333"),(11,"13333")]][10*p.val+5*d.toNat+s.val]!

theorem safe (p : Stage) (d : Bool) : (codes p d).all Dense.safe=true :=
  by decide +revert +kernel

set_option maxHeartbeats 6000000 in
private theorem checked (p : Stage) (d : Bool) (s : State) :
    Five.check (response p d s) (codes p d) (plans p d s) 8 (packet s)=true :=
  by decide +revert +kernel

def raw (p : Stage) (d : Bool) : Device where
  tape := codes p d
  action := response p d
  safe := safe p d
  run := fun {_ _ s} h =>
    Five.run_all (qs:=codes p d) (ps:=plans p d s) (s:=response p d s)
      (safe p d) h.base h.data (checked p d s)

theorem cost (p : Stage) (d : Bool) : (raw p d).cost=5 := rfl

structure Flags where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq, Repr

def packetCode (p : Stage) (q : State) : State :=
  [0,2,1,3,4, 1,3,0,2,4, 1,2,0,4,3][5*p.val+q.val]!
def mask (p : Stage) (q : State) : Nat :=
  [0,2,10,7,15, 0,2,8,5,10, 1,2,4,8,0][5*p.val+q.val]!
def flags (p : Stage) (q : State) : Flags :=
  let m := mask p q
  ⟨m.testBit 0,m.testBit 1,m.testBit 2,m.testBit 3⟩
def decode (p : Stage) (s : State) : State :=
  [3,4,0,2,1,3,0,2,1,4,0,2,3,4,1][5*p.val+s.val]!
def next (p : Stage) (q : State) (d : Bool) : State :=
  decode p (response p d (packetCode p q))

namespace Flags
def first (r : Flags) (w : List Bool) := subtract w r.a
def second (r : Flags) (w : List Bool) := subtract (r.first w) r.b
def third (r : Flags) (w : List Bool) := subtract (r.second w) r.c
def fourth (r : Flags) (w : List Bool) := subtract (r.third w) r.d
def count (r : Flags) := r.a.toNat+r.b.toNat+r.c.toNat+r.d.toNat
def outgoing (r : Flags) (w : List Bool) : Flags :=
  ⟨terminal w r.a,terminal (r.first w) r.b,terminal (r.second w) r.c,terminal (r.third w) r.d⟩

theorem append (r : Flags) (u v : List Bool) :
    r.first (u++v)=r.first u++(r.outgoing u).first v ∧
    r.second (u++v)=r.second u++(r.outgoing u).second v ∧
    r.third (u++v)=r.third u++(r.outgoing u).third v ∧
    r.fourth (u++v)=r.fourth u++(r.outgoing u).fourth v ∧
    r.outgoing (u++v)=(r.outgoing u).outgoing v := by
  simp only [first,second,third,fourth,outgoing,Tandem.subtract_append,Tandem.terminal_append]
  simp

theorem difference (r : Flags) (w : List Bool) :
    (value (r.fourth w)+r.count)%2^w.length=value w := by
  have h := Tandem.balance w r.a
  have g := Tandem.balance (r.first w) r.b
  have t := Tandem.balance (r.second w) r.c
  have z := Tandem.balance (r.third w) r.d
  have e : value (r.fourth w)+r.count=value w+2^w.length*(r.outgoing w).count := by
    simp only [outgoing,count,Nat.mul_add,first,second,third,fourth,Tandem.length] at *
    omega
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (PairLatch.bound w)]

end Flags

theorem charge (q : State) : (flags 0 q).count=q.val := by decide +revert +kernel

theorem update (p : Stage) (q : State) (d : Bool) :
    flags (advance p) (next p q d)=(flags p q).outgoing [d] := by decide +revert +kernel

end Rule30.Two.Feedback.Five.Fourth
