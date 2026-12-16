import Rule30.QueueVetoFuseTrackSplice
import Rule30.QueueVetoFuseTrackHistoryResult

/-! Prefixes of variable width in reverse spatial order. A record
describes the phase and the literal word at the first disagreement
with the western medium. Its four links account for all possible
trailing input pairs in a predecessor. -/
namespace Rule30.QueueVeto.FuseTrack.Velocity
open Rotor.Front.Pair.Compass.Queue.Flare
open Splice (pack left right)
set_option maxRecDepth 8192
set_option Elab.async false

structure Record where
  p : Nat
  n : Nat
  cost : Nat
  u : Nat
  raw : Nat

def decode (z : Nat) : Record :=
  ⟨z%256,(z >>> 8)%64,(z >>> 14)%8192,(z >>> 27)%2^53,z⟩

def Record.link (r : Record) (j : Nat) := (r.raw >>> (80+44*j))%8192
def Record.extra (r : Record) (j : Nat) := (r.raw >>> (93+44*j))%2^31

def Valid (r : Record) :=
  r.p<143 ∧ 0<r.n ∧ r.n≤53 ∧ r.u<2^r.n ∧
  r.u.testBit (r.n-1)≠bit r.p ∧
  (r.cost≤3455 ∨ (4096≤r.cost ∧ r.cost≤4260))

def lower (r : Record) := r.p*2^52+(r.u%2^(r.n-1))*2^(53-r.n)
def upper (r : Record) := lower r+2^(53-r.n)

private def roll : Nat := 0x33e9e1299d9c1e27dee2e462f8212d3dad08e7d3c2533b383c4fbdc5c8c5f0425a7b5a11
def cover (p : Int) := roll >>> ((-p)%143).toNat

private theorem full : ∀ j : Fin 286,roll.testBit j.val=bit (-↑j.val) := by decide +kernel

theorem read (p : Int) (j : Nat) (l : j<143) :
    (cover p).testBit j=bit (p-↑j) := by
  rw [cover,Nat.testBit_shiftRight,full ⟨_,by omega⟩]
  exact same (by dsimp;omega)

def drive (x : Nat) := (x >>> 2) ^^^ ((x >>> 1) ||| x)

theorem eval (x i : Nat) :
    (drive x).testBit i=localRule (x.testBit (i+2)) (x.testBit (i+1)) (x.testBit i) := by
  rw [drive,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    Nat.add_comm 1,Nat.add_comm 2]
  rfl

def shift (y x : Record) := (y.p+248-x.p)%143

def output (y : Record) := pack y.u y.n (cover (↑y.p-1))
def input (y x : Record) (j : Nat) :=
  pack (y.extra j) (y.n+shift y x-x.n) (pack x.u x.n (cover (↑x.p-1)))

def Allow (y x : Record) :=
  if y.cost<4096 then x.cost<4096 ∧ 29+x.cost≤3*shift y x+y.cost
  else x.cost<4096 ∨ x.cost+shift y x≤y.cost+1

def Legal (y x : Record) (j : Nat) :=
  let w := input y x j
  shift y x≤32 ∧ (x.p+38+shift y x)%143=y.p ∧ x.n≤y.n+shift y x ∧
  Allow y x ∧ w%4=j ∧ drive w%2^(y.n+31)=output y%2^(y.n+31)

end Rule30.QueueVeto.FuseTrack.Velocity
