import Rule30.CopperTwillControl

/-! The one-hot lanes resolve variable-length writes. Every unused slot has no high lane. A genuine slot has a single high symbol ID. -/
namespace Rule30.Copper.Twill
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Center.Reverse (word)
set_option Elab.async false

open DoubleRelay.Bobbin
variable {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)

def plan : Plan α where
  gather := gather c
  put := flag c
  n := a.n*a.maxOutput c
  bit x j q := decide (((send c q x)[j/a.n]?).map a.id=some (j%a.n))

def trace (w : List α) (e : Bool) := path (plan a c) w e
def signal (n : Nat) (r : Nat → Row) (i j : Nat) :=
  let p := plan a c
  cell r (width p n) (boundary p n i+1+2*j)
def lamp (n : Nat) (r : Nat → Row) (i k : Nat) (x : α) :=
  signal a c n r i (a.n*k+a.id x)

theorem hot (z : Option α) (x : α) : z.map a.id=some (a.id x) ↔ z=some x := by
  cases z with
  | none => simp
  | some y => exact ⟨fun h => congrArg some (a.inj y x (Option.some.inj h)),fun h => by rw [h];rfl⟩

theorem lit (u : List α) (x : α) (v : List α) (e : Bool)
    {k : Nat} (h : k<a.maxOutput c) (y : α) :
    let w := u++x::v
    lamp a c w.length (trace a c w e) u.length k y=true ↔
      (send c (next (plan a c) (acc (gather c) w ^^ e) u x) x)[k]?=some y := by
  have j := a.bound y
  have l : a.n*k+a.id y<(plan a c).n :=
    Nat.lt_of_lt_of_le (by rw [Nat.mul_succ];omega : a.n*k+a.id y<a.n*(k+1))
      (Nat.mul_le_mul_left _ h)
  let w := u++x::v
  change out (plan a c) w e u.length (a.n*k+a.id y)=true ↔ _
  rw [emitted _ u x v l]
  simp only [plan,decide_eq_true_eq,Nat.mul_add_div (show 0<a.n by omega),
    Nat.div_eq_of_lt j,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt j,hot]

def decode (n : Nat) (r : Nat → Row) (i k : Nat) :=
  a.all.find? (lamp a c n r i k)

theorem identified (u : List α) (x : α) (v : List α) (e : Bool)
    {k : Nat} (h : k<a.maxOutput c) :
    let w := u++x::v
    decode a c w.length (trace a c w e) u.length k=
      (send c (next (plan a c) (acc (gather c) w ^^ e) u x) x)[k]? := by
  dsimp only [decode]
  cases b : a.all.find? _ with
  | some y => exact ((lit a c u x v e h y).mp (List.find?_some b)).symm
  | none =>
    symm
    cases g : (send c _ x)[k]? with
    | none => rfl
    | some y =>
      exact False.elim (List.find?_eq_none.mp b y (a.complete y) ((lit a c u x v e h y).mpr g))

end Rule30.Copper.Twill
