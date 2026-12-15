import Rule30.CompassBellCrestTempoFieldCarryClaveClock

/-! The literal input flips one initial cell per one, at sites −24, −38, −52 and so on. There is no search for the first high and no command track in the negative case. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


def letter (w : Word) (t : Nat) := if t%14=10 then symbol w (t/14) else false
def row (w : Word) (i : Int) := base i ^^ letter w (-i).toNat

variable {r : Nat → Row} {w : Word} {t k j i : Nat}

theorem prior (h : Earlier w j) (l : t<tick j) : letter w t=false := by
  rw [letter]
  split
  · exact h _ (by unfold tick at l;omega)
  rfl

theorem atTick (w : Word) (j : Nat) : letter w (tick j)=symbol w j := by
  rw [letter,if_pos (by unfold tick;omega),show tick j/14=j by unfold tick;omega]

theorem past (w : Word) (l : w.length<j) : symbol w j=false := by
  rw [symbol,List.getElem?_eq_none (by simp;omega)];rfl

theorem early (h : Earlier w j) (l : t<tick j+i) :
    run (row w) t i=run base t i := by
  apply light_cone
  intro v a _
  rw [row,prior h (by unfold tick at *;omega),Bool.xor_false]

theorem front (h : First w j) : Rightmost (row w) base (-↑(tick j)) := by
  constructor
  · rw [row,show (-(-↑(tick j)):Int).toNat=tick j by omega,atTick,h.2]
    simp
  intro i g
  rw [row,prior h.1 (by unfold tick at *;omega),Bool.xor_false]

theorem advance (h : Earlier w j) (a : symbol w j=false) : Earlier w (j+1) := by
  intro i l
  rcases Nat.eq_or_lt_of_le (show i≤j by omega) with rfl|g
  · exact a
  exact h _ g

theorem driven (w : Word) : Driven (run (row w)) w := by
  intro j h
  refine ⟨fun _ _ _ a => early h a,?_⟩
  intro i _
  cases a : symbol w j
  · rw [early (advance h a) (by unfold tick;omega),Bool.xor_false]
  have q := ((front (w:=w) (j:=j) ⟨h,a⟩).after (tick j+i)).1
  rw [show -(↑(tick j):Int)+↑(tick j+i:Nat)=↑i by omega] at q
  rw [Bool.xor_true]
  exact Bool.eq_not_of_ne q

def exterior : Period := ⟨List.ofFn (fun j : Fin 728 => Mast.west 4 (728+j.val)),
  by rw [List.length_ofFn];decide⟩
def margin (w : Word) := 728*(tick w.length/728+1)
def code : Encoding where
  left := exterior
  right := ⟨[false],by decide⟩
  start w := -↑(margin w)
  data w := List.ofFn fun i : Fin (margin w+32) => row w (-↑(margin w)+↑i.val)

theorem left_read (n : Nat) : exterior.read n=Mast.west 4 (728+n) := by
  simp only [Period.read,exterior,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  exact Mast.periodic (by omega) (by omega) (by omega)

theorem outside (w : Word) (i : Int) (l : i< -↑(margin w)) :
    row w i=exterior.read (-↑(margin w)-i-1).toNat := by
  have b : letter w (-i).toNat=false := by
    rw [letter];split
    · exact past _ (by unfold margin tick at l;omega)
    rfl
  rw [row,b,Bool.xor_false,base,if_pos (by omega),left_read]
  exact Mast.periodic (by unfold margin at l;omega) (by omega) (by unfold margin at *;omega)

attribute [local irreducible] margin
theorem launch (w : Word) : code.row w=row w := by
  funext i
  rw [Encoding.row]
  simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · exact (outside _ _ (by assumption)).symm
  split
  · rw [show -(↑(margin w):Int)+↑(i- -↑(margin w)).toNat=i by omega]
  have h : 32≤i := by omega
  have b : seed<2^i.toNat :=
    Nat.lt_of_lt_of_le (by decide : seed<2^32) (Nat.pow_le_pow_right (by decide) (by omega))
  simp [Period.read,row,base,if_neg (by omega : ¬i<0),Nat.testBit_lt_two_pow b,
    show (-i).toNat=0 by omega,letter]

theorem cost (w : Word) : (code.data w).length≤14*w.length+770 := by
  simp only [code,List.length_ofFn]
  unfold margin tick;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
