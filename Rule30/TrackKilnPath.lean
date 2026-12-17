import Rule30.TrackKilnUnit

/-!
The three diagnostic switches act only on generated data. Outside
their fixed positions the trajectory is always ordinary Rule 30.
Turning all three off gives the unmodified orbit at all four dates.
-/
namespace Rule30.TrackKiln.Unit
open HiddenTile.Ivy.Fifo (Word)
open Plan Planes Packet
set_option Elab.async false
set_option maxHeartbeats 1300000

abbrev Switch := Nat → Bool
def off : Switch := fun _ => false
def base (i : Nat) : Int := 170*i
def keep (i : Nat) := decide (2≤i%4)
def live (f : Switch) (i : Nat) := allow i && f i

def flip (x : Row) (k width : Nat) (f : Switch) (j : Int) : Bool :=
  let m := j.toNat%170
  if 0≤j ∧ f (j.toNat/170)=true ∧ k≤m ∧ m<k+width then !(x j) else x j

theorem locations (x : Row) (k width : Nat) (f : Switch) (j : Int) :
    flip x k width f j≠x j ↔
      0≤j ∧ f (j.toNat/170)=true ∧ k≤j.toNat%170 ∧ j.toNat%170<k+width := by
  simp only [flip]
  split <;> simp_all

theorem quiet (x : Row) (k width : Nat) : flip x k width off=x := by
  funext j
  simp [flip,off]

private theorem bit (z d k r : Nat) (b : Bool) :
    (toggle z d k b).testBit r =
      if b=true ∧ d≤r ∧ r<d+k then !(z.testBit r) else z.testBit r := by
  cases b
  · simp [toggle]
  simp only [toggle,if_pos rfl,Nat.testBit_xor,Nat.testBit_shiftLeft,Packed.ones_bit]
  by_cases l : d≤r
  · have e : r-d<k ↔ r<d+k := by omega
    by_cases v : r<d+k <;> simp [l,e,v]
  simp [l]

variable {x : Row} {i t n z : Nat}

theorem flipHas (h : Has x (base i+t) n z) (fit : t+n≤170)
    (k width : Nat) (f : Switch) :
    Has (flip x (t+k) width f) (base i+t) n (toggle z k width (f i)) := by
  intro j e
  have g : 0≤base i+t+j := by unfold base;omega
  have a : (base i+t+j).toNat/170=i := by unfold base;omega
  have r : (base i+t+j).toNat%170=t+j := by unfold base;omega
  rw [bit,h j e,flip]
  simp only [g,a,r,true_and]
  congr 1
  apply propext
  exact and_congr_right' (by omega)

def one (x : Row) (u : Switch) := flip (run x 17) 116 2 u
def two (x : Row) (u v : Switch) := flip (run (one x u) 13) 109 2 (live v)
def three (x : Row) (u v r : Switch) := flip (run (two x u v) 29) 94 1 (live r)
def four (x : Row) (u v r : Switch) := run (three x u v r) 18

theorem unattended (x : Row) :
    one x off=run x 17 ∧ two x off off=run x 30 ∧
      three x off off off=run x 59 ∧ four x off off off=run x 77 := by
  have q : live off=off := by funext i;simp [live,off]
  simp only [one,two,three,four,q,quiet,←run_add]
  simp

def Loaded (x : Row) (i : Nat) (a : Bool) :=
  Has x (base i) 170 (seed (allow i) (keep i) a)

variable {a : Bool}

theorem Loaded.initial (h : Loaded x i a) : slice x (base i+123) 8=X a :=
  (slabRead h 123 8 (by decide)).trans (before _ _ _).2

theorem Loaded.first (h : Loaded x i a) (u : Switch) :
    Has (one x u) (base i+↑(17:Nat)) 136 (turn1 (allow i) (keep i) a (u i)) :=
  flipHas (h.after 17 (by decide)) (by decide) 99 2 u

theorem Loaded.second (h : Loaded x i a) (u v : Switch) :
    Has (two x u v) (base i+↑(30:Nat)) 110 (turn2 (allow i) (keep i) a (u i) (v i)) := by
  have p := (h.first u).after (m:=110) 13 (by decide)
  rw [show base i+↑(17:Nat)+↑(13:Nat)=base i+↑(30:Nat) by omega] at p
  exact flipHas p (by decide) 79 2 (live v)

theorem Loaded.third (h : Loaded x i a) (l : allow i=true) (u v r : Switch) :
    Has (three x u v r) (base i+↑(59:Nat)) 52 (turn3 (keep i) a (u i) (v i) (r i)) := by
  have p := (h.second u v).after (m:=52) 29 (by decide)
  rw [show base i+↑(30:Nat)+↑(29:Nat)=base i+↑(59:Nat) by omega,l] at p
  have d := flipHas p (by decide) 35 1 (live r)
  rw [live,l,Bool.true_and] at d
  exact d

theorem Loaded.final (h : Loaded x i a) (l : allow i=true) (u v r : Switch) :
    Has (four x u v r) (base i+↑(77:Nat)) 16 (turn4 (keep i) a (u i) (v i) (r i)) := by
  have p := (h.third l u v r).after (m:=16) 18 (by decide)
  rw [show base i+↑(59:Nat)+↑(18:Nat)=base i+↑(77:Nat) by omega] at p
  exact p

end Rule30.TrackKiln.Unit
