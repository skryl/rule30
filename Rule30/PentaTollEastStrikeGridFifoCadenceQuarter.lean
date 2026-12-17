import Rule30.PentaTollEastStrikeGridFifoCadenceLink

/-! One tap at half its toggle period has four phases a,b,!a,!b.
Two calibration readings suffice to rotate this sequence to 1100.
Once calibrated, the delay is additive and independent of all
current tape digits. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Quarter
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 850

def rotation (f : Nat → Bool) :=
  if f 0 then (if f 1 then 0 else 3) else if f 1 then 1 else 2
def count (f : Nat → Bool) := 4+rotation f

theorem bounds (f : Nat → Bool) : 4≤count f ∧ count f≤7 := by
  rw [count,rotation]
  split <;> split <;> omega

theorem normalized (f : Nat → Bool) (e : ∀i,f (i+2)=(!f i)) :
    f (count f)=true ∧ f (count f+1)=true := by
  have period (i : Nat) : f (4+i)=f i := by
    rw [show 4+i=i+2+2 by omega,e,e,Bool.not_not]
  rw [count,period,Nat.add_assoc,period,rotation]
  have e2 : f 2=(!f 0) := e 0
  have e3 : f 3=(!f 1) := e 1
  have e4 : f 4=f 0 := period 0
  cases u : f 0 <;> cases v : f 1 <;> simp [e4,e3,e2,u,v]

theorem blocked (f : Nat → Bool) (e : ∀i,f (i+2)=(!f i)) (b : Bool) (n : Nat) :
    f (count f+(2+b.toNat+4*n))=false := by
  have y : f (count f+b.toNat)=true := by
    cases b
    · exact (normalized f e).1
    exact (normalized f e).2
  induction n with
  | zero =>
    rw [show count f+(2+b.toNat+4*0)=count f+b.toNat+2 by omega,e,y];rfl
  | succ n ih =>
    rw [show count f+(2+b.toNat+4*(n+1))=count f+(2+b.toNat+4*n)+2+2 by omega,
      e,e,ih];rfl

def marker : Word := [true,false,false,false,false,false,false,false]
def width (k : Nat) := 2^(3*k+25)
def bias (c : Clock) (k : Nat) := Queue.skip (3*k) false + TrackChime.Cycle.pause c (3*k)
def base (c : Clock) (k : Nat) := Queue.launch (3*k) marker+bias c k
def test (c : Clock) (k n : Nat) :=
  c.row (base c k+width k*n) (c.tap (3*k+26))
def offset (c : Clock) (k : Nat) := bias c k+width k*count (test c k)

theorem pattern (c : Clock) (k n : Nat) : test c k (n+2)=(!test c k n) := by
  rw [test,test,Nat.mul_add,←Nat.add_assoc,width,←Nat.pow_succ]
  exact Bool.eq_not_of_ne (c.front _ _).1

theorem head (c : Clock) (k : Nat) (u : Word) :
    c.row (Queue.launch (3*k) u+offset c k) (c.tap (3*k+1))=u.headD false := by
  rw [offset,←Nat.add_assoc,bias,←Nat.add_assoc,width,
    c.periodic _ (3*k+25) _ _ (c.decreasing (by omega))]
  exact TrackChime.Cycle.unmask c _ _

theorem start (c : Clock) (k : Nat) :
    c.row (Queue.launch (3*k) marker+offset c k) (c.tap (3*k+26))=true := by
  rw [offset,←Nat.add_assoc]
  exact (normalized (test c k) (pattern c k)).1

theorem extra (k : Nat) (b : Bool) (w : Word) :
    Queue.launch (3*k) (marker++b::w) =
      Queue.launch (3*k) marker+width k*(2+b.toNat+4*Queue.body w) := by
  rw [Queue.added,Nat.add_comm,width,
    show Queue.limit (3*k) marker=3*k+24 by rfl,Nat.pow_succ 2 (3*k+24),Nat.mul_assoc,
    Queue.body,show 4+2*b.toNat+8*Queue.body w=2*(2+b.toNat+4*Queue.body w) by omega]

theorem longer (c : Clock) (k : Nat) (b : Bool) (w : Word) :
    c.row (Queue.launch (3*k) (marker++b::w)+offset c k) (c.tap (3*k+26))=false := by
  have g := blocked (test c k) (pattern c k) b (Queue.body w)
  rw [test,base,Nat.mul_add] at g
  rw [extra,offset,show Queue.launch (3*k) marker+width k*(2+b.toNat+4*Queue.body w)+
    (bias c k+width k*count (test c k))=Queue.launch (3*k) marker+bias c k+
      (width k*count (test c k)+width k*(2+b.toNat+4*Queue.body w)) by omega]
  exact g

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Quarter
