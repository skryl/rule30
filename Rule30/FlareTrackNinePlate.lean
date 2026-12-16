import Rule30.FlareTrackNine

/-! Independent literal bits in a stationary periodic installation. The western switch occupies one site. A row of inverted data slots has a fixed sentinel. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nine
open HiddenTile.Ivy.Fifo (Word)
open Center (word_bit)
open Center.Reverse (short)
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x : Row} {a b : Bool} {w e : Word} {j i n d r k : Nat}

def lane (i : Nat) : Int := 153+143*↑i

/-- Slot j uses only the complemented j-th letter. The sentinel is high. -/
def row (b : Bool) (d : Nat) (e : Word) : Row := fun z =>
  if z=271 then b else
  if lane d≤z ∧ z≤lane (d+e.length) ∧ (z-lane d)%143=0 then
    !e[((z-lane d)/143).toNat]?.getD false
  else bit (38+z)

theorem control (d : Nat) (e : Word) (b : Bool) : row b d e 271=b := by simp [row]

theorem letter (d : Nat) (e : Word) (b : Bool) (h : i≤e.length) :
    row b d e (lane (d+i))=(!(e[i]?.getD false)) := by
  rw [row,if_neg (by unfold lane;omega),if_pos (by unfold lane;omega),
    show ((lane (d+i)-lane d)/143).toNat=i by unfold lane;omega]

theorem outside (d : Nat) (e : Word) (b : Bool) (z : Int) (v : z≠271)
    (h : ∀j≤e.length,z≠lane (d+j)) :
    row b d e z=bit (38+z) := by
  rw [row,if_neg v,if_neg]
  intro g
  apply h ((z-lane d)/143).toNat <;> unfold lane at * <;> omega

theorem room (d : Nat) (e : Word) (b : Bool) (z : Int) (t : z<lane d) (v : z≠271) :
    row b d e z=bit (38+z) :=
  outside d e b z v (fun j _ => by unfold lane at *;omega)

theorem protect (v : 0<d) (e : Word) : locked (row true d e) := by
  have g : ∀z : Int,z<271 → row true d e z=bit (38+z) :=
    fun z a => room d e true z (by unfold lane;omega) (by omega)
  have h (z : Int) (l : z<295) (u : z≠271) : row true d e z=bit (38+z) :=
    room d e true z (by unfold lane;omega) u
  have t : gate 20=266 := by decide
  refine ⟨⟨fun z a => ?_,?_⟩,?_⟩
  · rw [g _ (by omega)]
    exact same (by omega)
  · rw [t, wrd, wrd, wrd, wrd, wrd, wrd, wrd, wrd,
      h _ (by decide) (by decide),h _ (by decide) (by decide),h _ (by decide) (by decide),
      h _ (by decide) (by decide),h _ (by decide) (by decide),
      show (266: Int)+1+1+1+1+1=271 from rfl,control,h _ (by decide) (by decide)]
    decide
  rw [terminal,t,h _ (by decide) (by decide)]
  decide

def starts (e : Word) (i : Nat) :=
  i≤e.length ∧ (∀j<i,e[j]?=some true) ∧ e[i]?.getD false=false

theorem front (g : starts e i) : Base (row false d e) (board (d+i)) 47 := by
  intro z t
  have a : row false d e z=bit (38+z) := by
    rw [row]
    split
    · subst z;decide
    split
    · rename_i l
      rw [g.2.1 _ (by unfold lane at *;rw [location] at t;omega)]
      rw [same (i:=38+z) (j:=48) (by unfold lane at *;omega)]
      decide
    rfl
  rw [a];exact same (by rw [location];omega)

theorem armed (g : starts e i) : pulse (row false d e) (d+i) := by
  have p := front (d:=d) g
  have l (z : Int) (f : board (d+i)≤z) (r : z<board (d+i)+5)
      (u : z≠board (d+i)+1) : row false d e z=bit (38+z) := by
    apply outside
    · rw [location] at f r u
      omega
    intro j _
    rw [location] at f r u
    unfold lane
    omega
  have e1 := letter d e false g.1
  rw [g.2.2,show lane (d+i)=board (d+i)+1 by rw [location];unfold lane;omega] at e1
  have q : Center.Reverse.word (row false d e) (board (d+i)) 5=26 := by
    rw [wrd, wrd, wrd, wrd, wrd, wrd,e1,l _ (by omega) (by omega) (by omega),
      l _ (by omega) (by omega) (by omega),l _ (by omega) (by omega) (by omega),
      l _ (by omega) (by omega) (by omega)]
    rw [same (i:=38+(board (d+i))) (j:=47) (by rw [location];omega),
      same (i:=38+(board (d+i)+1+1)) (j:=49) (by rw [location];omega),
      same (i:=38+(board (d+i)+1+1+1)) (j:=50) (by rw [location];omega),
      same (i:=38+(board (d+i)+1+1+1+1)) (j:=51) (by rw [location];omega)]
    decide
  refine ⟨?_,?_⟩
  · rw [show center (board (d+i)) 0=board (d+i) by unfold center;simp]
    exact p
  rw [show center (board (d+i)) 0=board (d+i) by unfold center;simp,q]
  decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nine
