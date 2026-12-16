import Rule30.CopperTwillPane

/-! An arbitrary carry-dependent bit is a literal Rule 30 cell on the same orbit as the register. After two commands the original state is restored. -/
namespace Rule30.Copper.Twill
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Center.Reverse (word)
set_option Elab.async false

def skip (k : Nat) := 23*count 0 k+3
def age (k : Nat) := 78*skip k+5
def spot (n k : Nat) := 8+13*(209*↑(count 0 n)-3*↑(skip k) : Int)
def cell (r : Nat → Row) (n k : Nat) := r (age k) (spot n k)

theorem position (u v : Script) (f : Lens) :
    let w := last (f true)::padded (Weft.next (count 0 u.length)) v
    atSite (front (coast (before u f++w).length) w)=spot (u++display f::v).length u.length := by
  have q := Weft.strip (u++display f::v)
  rw [parts,List.length_append,beforeSize] at q
  dsimp only
  rw [List.length_append,beforeSize]
  unfold atSite site front coast spot skip
  omega

theorem showCell (u v : Script) (f : Lens) (q : Bool)
    (h : u.foldl applyTo .first=pin q) :
    let w := u++display f::v
    cell (run (board w .first)) w.length u.length=f q := by
  have p := observeRaw (before u f) (padded (Weft.next (count 0 u.length)) v) (f true)
  dsimp only at p ⊢
  rw [position,beforeSize,beforeState u f q h] at p
  rw [cell,board,parts]
  exact p

def gate (f : Lens) : Script := [display f,restore f]

theorem carries (f : Lens) (s : State) : (gate f).foldl applyTo s=s := backs f s

theorem once (u v : Script) (f : Lens) (q : Bool)
    (h : u.foldl applyTo .first=pin q) :
    let w := u++gate f++v
    cell (run (board w .first)) w.length u.length=f q ∧
      run (board w .first) (tick (u.length+2)) (place w.length (u.length+2)+4)=q := by
  dsimp only
  refine ⟨?_,?_⟩
  · rw [List.append_assoc]
    exact showCell _ (restore f::v) _ _ h
  have p := (Skein.indicators (u++gate f) v).1
  rw [show (u++gate f).length=u.length+2 by rw [List.length_append];rfl,
    List.foldl_append,carries,h] at p
  rw [p]
  cases q <;> decide

end Rule30.Copper.Twill
