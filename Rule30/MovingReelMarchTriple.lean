import Rule30.MovingReelMarchDuoFinite

/-!
Three independent input cells feed a fifty-cell memory. One KEEP
pass implements a toggle and a controlled XOR. Two passes preserve
every bit irrespective of the unexamined eastern continuation.
-/
namespace Rule30.MovingReel.March.Triple
open Cache (keep)
open Echo (Segment Has Runs sound)
open Center.Reverse (word)

def raw (a b c : Bool) :=
  0xdfe92dd284a+(if a then 2^26 else 0)+(if b then 2^29 else 0)+(if c then 2^32 else 0)

def code (a b c : Bool) : Nat :=
  match a,b,c with
  | false,false,false => 0x12f524edd284a
  | true,false,false => 0xdfd6b2dd284a
  | false,true,false => 0x1bb24edd284a
  | true,true,false => 0x31eceb2dd284a
  | false,false,true => 0x151b24edd284a
  | true,false,true => 0x1deceb2dd284a
  | false,true,true => 0x2d1b24edd284a
  | true,true,true => 0x344ceb2dd284a

def source (a b c : Bool) : Segment := ⟨50,raw a b c⟩
def record (a b c : Bool) : Segment := ⟨50,code a b c⟩
def passes (n : Nat) := List.replicate n keep

def loadLog (a b c : Bool) : List (Nat × Segment) :=
  match a,b,c with
  | false,false,false => [
    (0x248063f,⟨52,0x244524edd284a⟩),
    (0x291e07f,⟨51,0x42fd6b2dd284a⟩),
    (0xc1d13f,⟨51,0x52f524edd284a⟩),
    (0x2094604,⟨57,0x3cdfd6b2dd284a⟩),
    (0x215ffff,⟨50,0x12f524edd284a⟩)]
  | true,false,false => [
    (0xce0c07,⟨53,0x383fcb2dd284a⟩),
    (0xe042b,⟨58,0x1ef44524edd284a⟩),
    (0x3807ff,⟨57,0x1f42fd6b2dd284a⟩),
    (0x30028ce,⟨61,0x7a52f524edd284a⟩),
    (0x27fffff,⟨50,0xdfd6b2dd284a⟩)]
  | false,true,false => [
    (0x388e103,⟨53,0x141bb24edd284a⟩),
    (0x2419c26,⟨56,0x5b44ceb2dd284a⟩),
    (0xe0f803,⟨59,0x1e01bb24edd284a⟩),
    (0x3980493,⟨62,0x2f5b44ceb2dd284a⟩),
    (0x1ffffff,⟨50,0x1bb24edd284a⟩)]
  | true,true,false => [
    (0x20e8ca7,⟨51,0x23186b2dd284a⟩),
    (0x301c813,⟨55,0x16d1b24edd284a⟩),
    (0xf2613b,⟨55,0x4b1eceb2dd284a⟩),
    (0x324040f,⟨59,0x366d1b24edd284a⟩),
    (0x11fffff,⟨50,0x31eceb2dd284a⟩)]
  | false,false,true => [
    (0x1840303,⟨56,0xd9d8cd4edd284a⟩),
    (0x381047f,⟨57,0x12c826eb2dd284a⟩),
    (0x981ff,⟨58,0x358d1b24edd284a⟩),
    (0xfe4007,⟨60,0xb39deceb2dd284a⟩),
    (0x7fffff,⟨50,0x151b24edd284a⟩)]
  | true,false,true => [
    (0x26104a7,⟨53,0x226eb2dd284a⟩),
    (0x20c87ff,⟨51,0x151b24edd284a⟩),
    (0x29c0bb,⟨53,0x19deceb2dd284a⟩),
    (0x211584d,⟨56,0x4151b24edd284a⟩),
    (0x228ffff,⟨50,0x1deceb2dd284a⟩)]
  | false,true,true => [
    (0x29f303,⟨52,0x6d1b24edd284a⟩),
    (0x24b3087,⟨54,0xb1eceb2dd284a⟩),
    (0x3240407,⟨59,0x366d1b24edd284a⟩),
    (0x187809b,⟨61,0x114b1eceb2dd284a⟩),
    (0x33fffff,⟨50,0x2d1b24edd284a⟩)]
  | true,true,true => [
    (0x218323f,⟨51,0x3d406b2dd284a⟩),
    (0x24c0087,⟨56,0x6c1bb24edd284a⟩),
    (0x33870e4,⟨57,0xb344ceb2dd284a⟩),
    (0x3810859,⟨61,0x11e01bb24edd284a⟩),
    (0x27fffff,⟨50,0x344ceb2dd284a⟩)]

def passLog (a b c : Bool) : List (Nat × Segment) :=
  match a,b,c with
  | false,false,false => [
    (0x21403ff,⟨50,0xdfd6b2dd284a⟩)]
  | true,false,false => [
    (0x215f3a1,⟨50,0x12f524edd284a⟩)]
  | false,true,false => [
    (0x2564733,⟨50,0x344ceb2dd284a⟩)]
  | true,true,false => [
    (0x32ba18b,⟨50,0x2d1b24edd284a⟩)]
  | false,false,true => [
    (0x22899f9,⟨50,0x1deceb2dd284a⟩)]
  | true,false,true => [
    (0x4344ff,⟨50,0x151b24edd284a⟩)]
  | false,true,true => [
    (0x111aafa,⟨50,0x31eceb2dd284a⟩)]
  | true,true,true => [
    (0x20017ff,⟨50,0x1bb24edd284a⟩)]

set_option maxHeartbeats 4800000
set_option maxRecDepth 8000

theorem load (a b c : Bool) : Runs (passes 5) (source a b c) (record a b c) := by
  apply sound (ws:=loadLog a b c)
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem pass (a b c : Bool) : Runs [keep] (record a b c) (record (!a) b (c ^^ b)) := by
  apply sound (ws:=passLog a b c)
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem hold (a b c : Bool) (k : Nat) : Runs (passes (2*k)) (record a b c) (record a b c) := by
  induction k with
  | zero => exact sound (ws:=[]) (by cases a <;> cases b <;> cases c <;> decide +kernel)
  | succ k ih =>
    have f : Runs [keep,keep] (record a b c) (record (!(!a)) b ((c ^^ b) ^^ b)) :=
      Echo.Runs.join (pass a b c) (pass (!a) b (c ^^ b))
    rw [Bool.not_not,show (c ^^ b ^^ b)=c by cases b <;> cases c <;> decide] at f
    rw [show 2*(k+1)=2*k+2 by omega,passes,List.replicate_succ,List.replicate_succ]
    intro p z e h
    exact Echo.Runs.join f ih e h

def toggle (a b c : Bool) := a ^^ (!b && !c)

theorem low {a b c : Bool} {z : Row} (e : Has z (record a b c)) :
    Has z (Duo.stored (toggle a b c) a) := by
  change word z 0 41=Duo.hidden (toggle a b c) a
  rw [←cropped _ _ 41 50 (by decide),show word z 0 50=code a b c from e]
  cases a <;> cases b <;> cases c <;> decide +kernel

end Rule30.MovingReel.March.Triple
