import Rule30.DoubleRelayBobbinTrackPostCueLane

/-! One cell behind a rightmost difference, Rule 30 evolves
by XOR with the complement of a single common eastern bit.
That bit is known stock. A 101-step stock period has 48 zeros. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Cue
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 1800
open Rotor.Front.Pair.Compass (stock bit)

def light (t : Nat) := stock (90+t) (-13614)

def parity : Nat → Bool
  | 0 => false
  | n+1 => parity n ^^ (!light (13377+n))

theorem even : parity 101=false := by decide +kernel

theorem period (t n : Nat) : light (13377+101*n+t)=light (13377+t) := by
  unfold light stock
  apply bit.same
  omega

def diff (x y : Row) (t : Nat) :=
  Ruler.frame x t (-13616) ^^ Ruler.frame y t (-13616)

variable {x y : Row} {t : Nat}

theorem oneBehind (d : Rightmost x y (-13615))
    (e : Ruler.frame y t (-13614)=light t) :
    diff x y (t+1)=(diff x y t ^^ (!light t)) := by
  have z := d.after t
  have s : Ruler.frame x t (-13615)≠Ruler.frame y t (-13615) := z.1
  have r : Ruler.frame x t (-13614)=Ruler.frame y t (-13614) :=
    z.2 _ (by omega)
  have a : ∀i j k l b : Bool,k≠l →
      ((i ^^ (k || b)) ^^ (j ^^ (l || b)))=((i ^^ j) ^^ (!b)) := by decide
  rw [diff,Ruler.add,Ruler.add y,Rotor.tick,Rotor.tick]
  change ((Ruler.frame x t (-13616) ^^ (Ruler.frame x t (-13615) || Ruler.frame x t (-13614))) ^^
    (Ruler.frame y t (-13616) ^^ (Ruler.frame y t (-13615) || Ruler.frame y t (-13614))))=_
  rw [r,e]
  exact a _ _ _ _ _ s

theorem segment (d : Rightmost x y (-13615))
    (e : ∀s<14690,Ruler.frame y s (-13614)=light s)
    (n u : Nat) (l : 13377+101*n+u≤14690) :
    diff x y (13377+101*n+u)=(diff x y (13377+101*n) ^^ parity u) := by
  induction u with
  | zero => rw [Nat.add_zero,parity,Bool.xor_false]
  | succ u ih =>
    rw [←Nat.add_assoc,oneBehind d (e _ (by omega)),ih (by omega),period,parity,Bool.xor_assoc]

theorem same (d : Rightmost x y (-13615))
    (e : ∀s<14690,Ruler.frame y s (-13614)=light s)
    (n : Nat) (l : n≤13) : diff x y (13377+101*n)=diff x y 13377 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,segment d e _ _ (by omega),even,Bool.xor_false]
    exact ih (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Post.Cue
