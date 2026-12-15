import Rule30.CompassBellCrestTempoFieldCarryLiltScan

/-! An observation on every eastward ray of the uncertain western interval. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
open Pulse (Word)
open Recur
open Choral


open Rule30.HiddenTile (Strip)
open Rule30.HiddenTile.Pine (Below)
open Rule30.HiddenTile.Pace (roll)
open Rule30.HiddenTile.Difference.Pivot.Tempo.Field (packet)
open Routing.Op (LeftEq)

variable {x y : Row} {z : Int} {n d i : Nat} {b : Bool}

theorem primerPair (h : Below x 0 (push 0 b n y)) (l : i<n) :
    Strip (run x i) (0-↑i-2) 2 ((primer b).testBit i).toNat := by
  induction n generalizing y with
  | zero => omega
  | succ n ih =>
    rw [push] at h
    by_cases a : i<n
    · exact ih h a
    rw [show i=n by omega]
    have g : Rule30.HiddenTile.Pine.Band x 0 (1,(x 0).toNat) := by
      intro j q
      change j<1 at q
      rw [show j=0 by omega,Int.natCast_zero,Int.add_zero];cases x 0 <;> decide
    exact (travel h g).1.pair

theorem packetAt (h : BaseAt x z y n) (l : d<n) :
    Strip (run x (8*d)) (z+↑n-↑d-9) 9 packet := by
  induction d generalizing x n with
  | zero =>
    cases n
    · omega
    rw [Nat.mul_zero,run,Int.natCast_zero,Int.sub_zero]
    exact h.fitted.last
  | succ d ih =>
    cases n
    · omega
    rename_i n
    rw [show 8*(d+1)=8+8*d by omega,run_add,show z+↑(n+1:Nat)-↑(d+1:Nat)-9=z+↑n-↑d-9 by omega]
    exact ih h.next (by omega)

theorem maskAt (h : LeftEq x (Recur.load b y)) :
    Strip (run x 1100) (-1111) 11 (mask 9 b) := by
  intro i l
  have g := (Recur.start h).arrive.1 (-1111+↑i) (by omega)
  rw [plug,if_neg (by omega),show ((-1111:Int)+↑i-(0-1111)).toNat=i by omega] at g
  exact g

theorem witness (h : LeftEq x (Recur.load b y)) (p : Nat) (l : p<2310) :
    ∃t : Nat,p+2*t<2390 ∧
      run x t (-2310+↑p+↑t)=(roll (pad b) t).testBit p := by
  by_cases f : 110≤p
  · let i := (2309-p)/2
    let r := p-(2308-2*i)
    have g : i<1100 ∧ r<2 ∧ 2308-2*i+r=p ∧ p+2*i<2390 := by unfold r i;omega
    have a := (primerPair (n:=1100) (b:=b) (y:=plug 0 (Recur.card b) (Recur.mount y))
      h g.1) r g.2.1
    rw [←(pair _ _ g.1).1,cutBit _ _ g.2.1,g.2.2.1,
      show 0-↑i-2+↑r= -2310+↑p+↑i by omega] at a
    exact ⟨i,g.2.2.2,a⟩
  by_cases u : p<99
  · let i := (98-p)/9
    let r := p-(90-9*i)
    have g : i<11 ∧ r<9 ∧ 90-9*i+r=p ∧ p+2*(1100+8*i)<2390 := by unfold r i;omega
    have a := (packetAt (Recur.start h).stage.1 (d:=i) (by omega)) r g.2.1
    rw [←run_add,←pins b _ g.1,cutBit _ _ g.2.1,g.2.2.1,
      show (0:Int)-1182+↑(71:Nat)-↑i-9+↑r= -2310+↑p+↑(1100+8*i:Nat) by omega] at a
    exact ⟨_,g.2.2.2,a⟩
  have a := maskAt h (p-99) (by omega)
  rw [←slot,cutBit _ _ (by omega),show 99+(p-99)=p by omega,
    show (-1111:Int)+↑(p-99:Nat)= -2310+↑p+↑(1100:Nat) by omega] at a
  exact ⟨1100,by omega,a⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
