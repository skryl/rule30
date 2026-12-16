import Rule30.MovingReelMarchEchoStrip

/-!
Transfer both FIFO bits into a common 26-cell prefix. The cells
beyond this prefix preserve both pending values. Extra
pairs of KEEP passes preserve every case.
-/
namespace Rule30.MovingReel.March.Duo
open Drive (Command)
open Cache (keep)
open Echo (Segment Runs Has West valid sound)
open Center.Reverse (word)

def write : Command := ⟨0x14e3530,0x163a,0x81808e⟩
def put := write::List.replicate 6 keep
def take := List.replicate 3 keep

def hidden (a b : Bool) : Nat :=
  match a,b with
  | false,false => 0x1b24edd284a
  | false,true => 0x1d6b2dd284a
  | true,false => 0x1524edd284a
  | true,true => 0xceb2dd284a

def window (a b : Bool) : Nat :=
  match a,b with
  | false,false => 0x3876e8
  | false,true => 0x3130e8
  | true,false => 0x76e8
  | true,true => 0x130e8

def live (a b : Bool) : Segment := ⟨24,Fifo.pair a b⟩
def stored (a b : Bool) : Segment := ⟨41,hidden a b⟩
def reply (a b : Bool) : Segment := ⟨22,window a b⟩

def putLog (a b : Bool) : List (Nat × Segment) :=
  match a,b with
  | false,false => [
    (0x330815,⟨29,0x17d92906⟩),
    (0xf1300f,⟨31,0x2133b24a⟩),
    (0x27f0007,⟨33,0x407d284a⟩),
    (0xc04455,⟨38,0x30b2dd284a⟩),
    (0x1857818,⟨41,0x1b24edd284a⟩),
    (0xefc107,⟨41,0xceb2dd284a⟩),
    (0x185781f,⟨41,0x1b24edd284a⟩)]
  | false,true => [
    (0x300c463,⟨28,0xbf92906⟩),
    (0x2003800,⟨37,0x77bb3b24a⟩),
    (0x33c600f,⟨38,0x36307d284a⟩),
    (0x3c38107,⟨40,0x444edd284a⟩),
    (0x2052217,⟨44,0x6fcb2dd284a⟩),
    (0xe1c023,⟨48,0xe4524edd284a⟩),
    (0xcfcfff,⟨41,0x1d6b2dd284a⟩)]
  | true,false => [
    (0x3812308,⟨29,0x1d97a906⟩),
    (0x1ca4602,⟨33,0x1d3b3b24a⟩),
    (0xe1381,⟨38,0x39c07d284a⟩),
    (0x2322072,⟨42,0x3d6b2dd284a⟩),
    (0x780131,⟨47,0x2f524edd284a⟩),
    (0x21401cf,⟨50,0xdfd6b2dd284a⟩),
    (0x9fffff,⟨41,0x1524edd284a⟩)]
  | true,true => [
    (0x210096f,⟨27,0x25d2906⟩),
    (0x3842407,⟨31,0x6263b24a⟩),
    (0x3c0121,⟨37,0x6b701284a⟩),
    (0x3900031,⟨43,0x4bd4edd284a⟩),
    (0x3028c55,⟨46,0x376eb2dd284a⟩),
    (0x20000bf,⟨51,0x151b24edd284a⟩),
    (0xefffff,⟨41,0xceb2dd284a⟩)]

def turnLog (a b : Bool) : List (Nat × Segment) :=
  match a,b with
  | false,false => [
    (0xefc107,⟨41,0xceb2dd284a⟩)]
  | false,true => [
    (0x94f8cb,⟨41,0x1524edd284a⟩)]
  | true,false => [
    (0xcfc878,⟨41,0x1d6b2dd284a⟩)]
  | true,true => [
    (0x185781f,⟨41,0x1b24edd284a⟩)]

def takeLog (a b : Bool) : List (Nat × Segment) :=
  match a,b with
  | false,false => [
    (0x30060fa,⟨25,0x1d78f7⟩),
    (0x34c17f,⟨25,0x1ef98f7⟩),
    (0xb1e1e7,⟨24,0x4f98f7⟩)]
  | false,true => [
    (0x3390027,⟨25,0x1f98f7⟩),
    (0x243c10b,⟨28,0x74f98f7⟩),
    (0x12c67ff,⟨24,0xaf98f7⟩)]
  | true,false => [
    (0x2108233,⟨27,0x103f8f7⟩),
    (0xc904cd,⟨30,0x23bd98f7⟩),
    (0x23f0fff,⟨24,0xf7d8f7⟩)]
  | true,true => [
    (0x314321f,⟨23,0xd98f7⟩),
    (0x30f0067,⟨25,0xf7d8f7⟩),
    (0x151ff09,⟨24,0x1598f7⟩)]

set_option maxHeartbeats 4000000
set_option maxRecDepth 9000

theorem save (a b : Bool) : Runs put (live a b) (stored a b) := by
  apply sound (ws:=putLog a b)
  cases a <;> cases b <;> decide +kernel

theorem turn (a b : Bool) : Runs [keep] (stored a b) (stored (!a) (!b)) := by
  apply sound (ws:=turnLog a b)
  cases a <;> cases b <;> decide +kernel

theorem returnPair (a b : Bool) : Runs take (reply a b) (live a b) := by
  apply sound (ws:=takeLog a b)
  cases a <;> cases b <;> decide +kernel

theorem wait (a b : Bool) (k : Nat) :
    Runs (List.replicate (2*k) keep) (stored a b) (stored a b) := by
  induction k with
  | zero => exact sound (ws:=[]) (by cases a <;> cases b <;> decide +kernel)
  | succ k ih =>
    have f : Runs [keep,keep] (stored a b) (stored (!(!a)) (!(!b))) :=
      Echo.Runs.join (turn a b) (turn (!a) (!b))
    rw [Bool.not_not,Bool.not_not] at f
    rw [show 2*(k+1)=2*k+2 by omega,List.replicate_succ,List.replicate_succ]
    intro p z e h
    exact Echo.Runs.join f ih e h

theorem common {z : Row} {a b : Bool} (e : Has z (stored a b)) :
    word z 0 26=0x2dd284a := by
  have h : word z 0 41=hidden a b := e
  rw [←cropped _ _ 26 41 (by decide),h]
  cases a <;> cases b <;> decide +kernel

theorem layout {z : Row} {a b : Bool} (e : Has z (stored a b)) :
    z 28=b ∧ (z 35 || !z 39)=a ∧ z 35=(a && b) := by
  have h : word z 0 41=hidden a b := e
  have q (j : Nat) (l : j<41) : z j=(hidden a b).testBit j := by
    rw [←h,Center.word_bit _ _ l,Int.zero_add]
  rw [←show (↑(28:Nat):Int)=28 by decide,←show (↑(35:Nat):Int)=35 by decide,
    ←show (↑(39:Nat):Int)=39 by decide,q _ (by decide),q _ (by decide),q _ (by decide)]
  cases a <;> cases b <;> decide +kernel

end Rule30.MovingReel.March.Duo
