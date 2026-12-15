import Rule30.CompassBellApertureSevenSoundPortDuoSource

/-! A common 39-bit preparation. The only changes to the initial
row are two independent literal switches. No inverse row fitting. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Duo
open Rotor.Front.Pair.Compass
open Queue
open Tower.Sentry
open Fast (Clock)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def payload (a b : Bool) := 0x5ca52e7e9c ^^^ (a.toNat <<< 33) ^^^ (b.toNat <<< 26)
def physical (a b : Bool) := Canal.lay 0 0 (payload a b)
def code := Canal.encode (fun _=>0) (fun w=>payload (w.headD false) (!w.tail.isEmpty))

variable (a b : Bool)

theorem encoded : code.row (tape a b)=physical a b := by
  rw [code,Canal.encoded]
  cases b <;> rfl

theorem pins :
    Tower.Sentry.flip (physical a b) 34=physical (!a) b ∧
    Tower.Sentry.flip (physical a b) 27=physical a (!b) := by
  have h : payload a b ^^^ 2^33=payload (!a) b ∧
      payload a b ^^^ 2^26=payload a (!b) := by
    cases a <;> cases b <;> decide +kernel
  unfold physical
  rw [show (34:Int)=0+1+↑(33:Nat) by decide,show (27:Int)=0+1+↑(26:Nat) by decide,
    Canal.complement,Canal.complement,h.1,h.2]
  exact ⟨rfl,rfl⟩

theorem top : Fast.Top (physical a b) 1 (payload a b) := Canal.upper 0 0 _

def clock : Clock where
  x := physical a b
  d := 1+35
  P := 2
  E := Queue.launch 0 (tape a b)
  B j := Canal.witness 0 (1+35) (2^(j+1))
  H := (top a b).returns (k:=35) (by cases a <;> cases b <;> decide +kernel)
  L := by
    intro j
    rw [show 2*2^j=2^(j+1) by rw [Nat.pow_add,Nat.mul_comm]]
    exact (Canal.lower 0 0 (payload a b)).changed _ _

theorem loaded : (clock a b).Loaded program := by
  have e : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (Ray.walk (payload a b) 1).testBit (36+i.val))=Fast.raw program := by
    cases a <;> cases b <;> decide +kernel
  apply Eq.trans _ e
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  rw [←(top a b).run 1 (36+i.val)]
  change frame (physical a b) 1 (1+35+1+↑i.val)=_
  apply congrArg (frame (physical a b) 1)
  omega

theorem locate (r j : Nat)
    (h : Ray.walk (payload a b >>> j) (2*2^r)=(payload a b >>> j) ^^^ 1) :
    (clock a b).tap r=1+↑j := by
  have u : Fast.Top (clock a b).x 1 (payload a b) := top a b
  exact (clock a b).locate (u.higher j) r h

theorem readAt (j t : Nat) :
    (clock a b).row t (1+↑j)=(Ray.walk (payload a b) (2*t)).testBit j :=
  (top a b).run (2*t) j

def first (a b : Bool) := if a then (if b then 257 else 33) else 3

theorem operand : (clock a b).tap 1=34 :=
  locate a b 1 33 (by cases a <;> cases b <;> decide +kernel)

theorem second : (clock a b).tap 4=27 :=
  locate a b 4 26 (by cases a <;> cases b <;> decide +kernel)

theorem labels :
    (clock a b).x ((clock a b).tap 1)=a ∧ (clock a b).x ((clock a b).tap 4)=(!b) := by
  rw [operand,second]
  change physical a b (1+↑(33:Nat))=a ∧ physical a b (1+↑(26:Nat))=(!b)
  rw [top,top]
  cases a <;> cases b <;> decide +kernel

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem reads :
    let c := clock a b
    c.row 0 (c.tap 1)=a ∧ c.row (first a b) (c.tap 4)=b := by
  intro c
  unfold c
  rw [Clock.zero,(labels a b).1,second,show (27:Int)=1+↑(26:Nat) by decide,readAt]
  cases a <;> cases b <;> decide +kernel

def rank (a : Bool) := 3*index a+2
def ray (a : Bool) := if a then 18 else 25

theorem terminalTap : (clock a false).tap (rank a)=1+↑(ray a) :=
  locate a false (rank a) (ray a) (by cases a <;> decide +kernel)

theorem terminal :
    let c := clock a false
    c.row (strobe a) (c.tap (rank a))=true := by
  intro c
  unfold c
  rw [terminalTap,readAt]
  cases a <;> decide +kernel

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Duo
