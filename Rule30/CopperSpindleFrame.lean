import Rule30.CopperSpindleUnits

/-! A complementary panel fixes frame length. Its eastern sentinel position after the first sweep depends on the live Hamming weight. -/
namespace Rule30.Copper.Spindle
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (machine)
set_option Elab.async false

def scale (n : Nat) := 2^(n.log2+2)
def side (w : Word) (d : Nat) := [false]++panel w++z d
def left (w : Word) := side w (16*scale w.length-15-20*w.length)
def right (w : Word) := side (w.map (!·)) (304*scale w.length+15-40*w.length)
def field (w : Word) := copies (8*scale w.length) (unit true)
def deck (w : Word) := left w++field w++right w

def install : Word → Word
  | [] => [false]
  | a::u => false::a::install u

def input (w : Word) : Weave.State := (true,install (deck w))

theorem load (u : Word) : (machine P).turn (true,install u)=(false,sub u) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have e : (machine P).turn (true,install (a::u))=
        let s := (machine P).turn (true,install u)
        (s.1,Track.emit P a++s.2) := rfl
    rw [e,ih];rfl

theorem bound (n : Nat) : 2*n+2≤scale n := by
  rw [scale,Nat.pow_succ]
  have := Nat.lt_log2_self (n:=n)
  omega

theorem border (w : Word) (d : Nat) :
    (sub (side w d)).length=1+20*w.length+20*mass w+d ∧
    ∀i,i<(sub (side w d)).length → i%2=0 → (sub (side w d))[i]?=some false := by
  rw [side,add,add,empty,show sub [false]=[false] by rfl]
  simp only [List.length_append,List.length_singleton,size,(shape w).1]
  refine ⟨by omega,?_⟩
  intro i h e
  by_cases b : i<1+20*w.length+20*mass w
  · rw [List.getElem?_append_left (by rw [List.length_append,(shape w).1];simp;omega)]
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.singleton_append,List.getElem?_cons_succ]
      exact (shape w).2 i (by rw [(shape w).1];omega) (by omega)
  rw [List.getElem?_append_right (by rw [List.length_append,(shape w).1];simp;omega),
    List.length_append,List.length_singleton,(shape w).1,z,List.getElem?_replicate,if_pos (by omega)]

theorem leftSize (w : Word) :
    (sub (left w)).length=16*scale w.length-14+20*mass w := by
  rw [left,(border _ _).1]
  have := bound w.length
  omega

theorem rightSize (w : Word) :
    (sub (right w)).length=304*scale w.length+16-20*mass w := by
  rw [right,(border _ _).1,List.length_map]
  have := bound w.length
  have := balance w
  omega

def lamp := sub (unit true)
theorem lampSize : lamp.length=8 := rfl

theorem fieldSize (w : Word) : (sub (field w)).length=64*scale w.length := by
  rw [field,blocks,width,show (sub (unit true)).length=8 by rfl];omega

theorem deckSize (w : Word) : (sub (deck w)).length=8*(48*scale w.length)+2 := by
  rw [deck,add,add,List.length_append,List.length_append,leftSize,fieldSize,rightSize]
  have := bound w.length
  have := balance w
  omega

def slot (w : Word) := 2*scale w.length-2+5*(mass w/2)
def active (w : Word) := decide (mass w%2=0)
def strip (w : Word) := z (slot w)++List.replicate (8*scale w.length) (active w)++
  z (40*scale w.length-slot w)

theorem interval (w : Word) : slot w+8*scale w.length≤48*scale w.length := by
  have := bound w.length
  have := balance w
  unfold slot;omega

theorem stripSize (w : Word) : (strip w).length=48*scale w.length := by
  rw [strip,List.length_append,List.length_append,size,size,List.length_replicate]
  have := interval w
  omega

end Rule30.Copper.Spindle
