import Rule30.HiddenFollowRecord
import Rule30.HiddenTileCascade

/-!
A local write certificate. A word of width 2d begins with an address
and has 2d−1 further cells. Two are the signed operands. The other
cells enable a gate. The target is one cell west of the address.

To certify that a chosen address value appears, encode that value
as zero. At each width, the finite graph computes a set of possible
recurrent words on any trajectory avoiding such gates. A rank can
stay constant only in that set. The next layer checks all four
extensions of each surviving word.
-/
namespace Rule30.HiddenFollow.Running
open HiddenTile HiddenTile.Relay

structure Gate where
  delay : Nat
  u : Nat
  v : Nat
  s : Bool
  t : Bool

def gate (code : Nat) : Gate :=
  ⟨code%16,(code>>>4)%32,(code>>>9)%32,code.testBit 14,code.testBit 15⟩

def Gate.inputs (g : Gate) (w : Nat) (b c : Bool) :=
  Cascade.change (Cascade.change w g.u b) g.v c

abbrev Gate.Valid (g : Gate) (width w : Nat) :=
  3≤g.delay ∧ g.delay≤9 ∧ 2*g.delay≤width+1 ∧
  g.u<width ∧ g.v<width ∧ g.u≠g.v ∧ width≤17 ∧
  (w.testBit g.u ^^ g.s)≠(w.testBit g.v ^^ g.t) ∧
  ∀ o a b c : Bool,
    (play (4 * g.inputs w b c + (2*a.toNat+o.toNat)) g.delay).testBit 0 =
      (o ^^ select a (b ^^ g.s) (c ^^ g.t))

structure Layer where
  width : Nat
  count : Nat
  survivors : Nat
  size : Nat
  shifts : Nat
  entries : Nat

namespace Layer

def point (a : Layer) (i : Nat) := (a.survivors >>> (20*i)) % 1048576

def code (a : Layer) (w : Nat) :=
  let shift := (a.shifts >>> (12*(w%64))) % 4096
  let index := (w/64+shift) % a.size
  let value := (a.entries >>> (37*index)) % 137438953472
  if value % 1048576=w+1 then value >>> 20 else 0

def rank (a : Layer) (w : Nat) :=
  let c := a.code w
  if c≥65536 then 0 else if c≥4096 then 64 else c

abbrev Core (a : Layer) (w : Nat) :=
  a.code w-4096 < a.count ∧ a.point (a.code w-4096)=w

abbrev Check (a : Layer) (w : Nat) :=
  if a.code w≥65536 then
    w.testBit 0=false ∧ (gate (a.code w)).Valid (a.width-1) (w/2)
  else ∀ q : Fin 4, let y := tick (w+2^a.width*q.val) % 2^a.width
                    a.rank y<a.rank w ∨ a.rank y=a.rank w ∧ a.Core w

end Layer

abbrev Extension (a b : Layer) :=
  b.width=a.width+2 ∧ ∀ i : Fin a.count, ∀ q : Fin 4,
    b.Check (a.point i.val+2^a.width*q.val)

end Rule30.HiddenFollow.Running
