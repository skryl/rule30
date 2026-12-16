import Rule30.TrackChimeFrostFlightParityWalk

/-! The second and third replies return far enough ahead of
the selection deadline. The common path back includes every
temporary divider. -/
namespace Rule30.TrackChime.Frost.Flight.Parity
open HiddenTile.Ivy.Fifo (Word)
open Online (At gapAt period)
set_option Elab.async false
set_option maxHeartbeats 500000

def mass (i : Nat) (u : Word) := 8^u.length*unitAt i

theorem split (i : Nat) (u : Word) (b : Bool) :
    Online.period i (b::u)=8*mass i u := by
  rw [Online.period,Drum.tail,mass,List.length_cons,Nat.pow_succ',Nat.mul_assoc]

theorem lowerDigit (u : Word) (b : Bool) : 3*8^u.length≤Snap.pack (b::u) := by
  induction u generalizing b with
  | nil => cases b <;> decide
  | cons d u ih =>
    rw [List.length_cons,Nat.pow_succ,Snap.pack]
    have := ih d;omega

theorem lengthMass (i : Nat) (u : Word) (b : Bool) :
    (b::u).length≤mass i u := by
  have a := Nat.lt_two_pow_self (n:=u.length)
  have y := Nat.pow_le_pow_left (show 2≤8 by decide) u.length
  have p : 0<unitAt i := Nat.two_pow_pos _
  rw [List.length_cons,mass]
  exact Nat.le_trans (by omega : u.length+1≤8^u.length) (Nat.le_mul_of_pos_right _ p)

variable {w u : Word} {n i : Nat} {b hot : Bool} {f : Stream}

theorem above (g : Online.At w i (b::u) n) : 3*mass i u<age w+n := by
  rw [g,Snap.beginTime,mass,←Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by have := lowerDigit u b;omega) (Nat.two_pow_pos _)

theorem margin (h : Feed w f) (g : Online.At w i (b::u) n) (l : mode w i n hot)
    {a c : Nat} (p : Echo f hot i (direct i n b) a c) :
    let x := 2*direct i n b+i
    let m := 2*mass i u
    x≤a ∧ c=a+8*m ∧ c+m<x+23*m := by
  obtain ⟨y,v⟩ := (echo h g l _ _).mp p
  have z := above g
  have s := lengthMass i u b
  have q := periodSize (walkTime g)
  rw [Online.tailStep i b u] at q
  rw [split] at q y v
  have a : n≤direct i n b := by rw [forward];omega
  dsimp only
  omega

theorem earlyReply {a c t d j : Nat}
    (e : c=a+8*d) (l : c+j<t) (m : t=c+d) :
    j<(c+j-a)/9+if (c+j-a)%9=0 then 0 else 1 := by
  split <;> omega

end Rule30.TrackChime.Frost.Flight.Parity
