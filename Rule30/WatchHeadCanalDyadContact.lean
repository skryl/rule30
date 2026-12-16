import Rule30.WatchHeadCanalDyadClock

/-! The two-bit setting. Logical records are encoded as b followed
by its complement. The leading data rails themselves are literal at
initialization and at the first two record completions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
open Watched.Control.Motion.Vault (Ray.walk)
open Fast (Clock)

variable (a b : Bool)

def sender := (short a b).clock [a,b]
def bornA := 266+68*a.toNat
def bornB := 1330+68*a.toNat+272*b.toNat
def slotA := if a || b then 45 else 44
def slotB := if b then 42 else 40+a.toNat
def restored := 28050-1020*a.toNat-4080*b.toNat
def slotC := if a then 38 else if b then 37 else 34
def slotD := if a || b then 33 else 28

theorem dates :
    2*Binary.elapsed program (tape [a,b]) 2=bornA a ∧
    2*Binary.elapsed program (tape [a,b]) 4=bornB a b ∧
    2*Binary.elapsed program (tape [a,b]) 8=restored a b ∧
    current [a,b] 2=init [b,!a] ∧ current [a,b] 4=init [!a,!b] ∧
    current [a,b] 8=init [a,b] := by
  cases a <;> cases b <;> exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,rfl,rfl,rfl⟩

theorem locate (r j : Nat)
    (h : Ray.walk (fuel a b >>> j) (2*2^r)=(fuel a b >>> j) ^^^ 1) :
    (sender a b).tap r=42+↑j :=
  (sender a b).locate ((upper a b).higher j) r h

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
set_option Elab.async false

theorem positions :
    let c := sender a b
    c.tap 1=95 ∧ c.tap 3=92 ∧ c.tap 5=42+↑(slotA a b) ∧
    c.tap 7=42+↑(slotB a b) ∧
    c.tap 9=42+↑(slotC a b) ∧ c.tap 11=42+↑(slotD a b) :=
  ⟨locate a b 1 53 (by cases a <;> cases b <;> decide +kernel),
    locate a b 3 50 (by cases a <;> cases b <;> decide +kernel),
    locate a b 5 _ (by cases a <;> cases b <;> decide +kernel),
    locate a b 7 _ (by cases a <;> cases b <;> decide +kernel),
    locate a b 9 _ (by cases a <;> cases b <;> decide +kernel),
    locate a b 11 _ (by cases a <;> cases b <;> decide +kernel)⟩

theorem sample (j t : Nat) :
    run (board a b) t (42+↑j+↑t)=(Ray.walk (fuel a b) t).testBit j :=
  (upper a b).run t j

theorem input : board a b 95=a ∧ board a b 92=b := by
  rw [show (95:Int)=42+↑(53:Nat) by decide,show (92:Int)=42+↑(50:Nat) by decide,
    upper,upper]
  cases a <;> cases b <;> decide +kernel

theorem generated :
    let c := sender a b
    let x := board a b
    run x (bornA a) (c.tap 3+↑(bornA a))=b ∧
    run x (bornA a) (c.tap 5+↑(bornA a))=(!a) ∧
    run x (bornB a b) (c.tap 5+↑(bornB a b))=(!a) ∧
    run x (bornB a b) (c.tap 7+↑(bornB a b))=(!b) := by
  obtain ⟨_,u,v,w,_⟩ := positions a b
  dsimp only
  rw [u,v,w,show (92:Int)=42+↑(50:Nat) by decide,sample,sample,sample,sample]
  cases a <;> cases b <;> decide +kernel

theorem rises :
    run (board false b) 265 ((sender false b).tap 5+265)=false ∧
    run (board a false) (bornB a false-1)
      ((sender a false).tap 7+↑(bornB a false-1:Nat))=false := by
  rw [(positions false b).2.2.1,(positions a false).2.2.2.1,
    show (265:Int)=↑(265:Nat) by decide,sample,sample]
  cases a <;> cases b <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
