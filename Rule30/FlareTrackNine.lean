import Rule30.FlareTrackCoincideEarlyPins
import Rule30.DoubleRelayBobbinTrackNineSignal

/-! A moving wave generates three consecutive high contacts near one fixed detector. All earlier contacts are low. A separate shield can keep the line dark forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nine
open HiddenTile.Ivy.Fifo (Word)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false
variable {x : Row} {a b : Bool} {w e : Word} {j i n d r k : Nat}

def board (k : Nat) := site (11*(k+1))
def pulse (x : Row) (k : Nat) := Wave x (board k) 0
def locked (x : Row) := Socket x 20 ∧ x (terminal 20)=true

def aPin (x : Row) (i : Nat) := run x (46+286*i) 131
def bPin (x : Row) (i : Nat) := run x (47+286*i) 130
def cPin (x : Row) (i : Nat) := run x (48+286*i) 129

theorem location (k : Nat) : board k=152+143*(k:Int) := by unfold board site;omega

theorem blocked (g : locked x) (i : Nat) :
    aPin x i=false ∧ bPin x i=false ∧ cPin x i=false := by
  have a := (g.1.protected g.2 (46+286*i)).1 131 (by decide)
  have b := (g.1.protected g.2 (47+286*i)).1 130 (by decide)
  have c := (g.1.protected g.2 (48+286*i)).1 129 (by decide)
  rw [show (46+286*i)%11=2 by omega] at a
  rw [show (47+286*i)%11=3 by omega] at b
  rw [show (48+286*i)%11=4 by omega] at c
  exact ⟨a.trans (by decide),b.trans (by decide),c.trans (by decide)⟩

theorem waiting (g : pulse x k) (u : i<k) :
    aPin x i=false ∧ bPin x i=false ∧ cPin x i=false := by
  have a := (Wave.run g (46+286*i)).1 131 (by unfold center;rw [location];omega)
  have b := (Wave.run g (47+286*i)).1 130 (by unfold center;rw [location];omega)
  have c := (Wave.run g (48+286*i)).1 129 (by unfold center;rw [location];omega)
  refine ⟨a.trans ?_,b.trans ?_,c.trans ?_⟩
  · rw [same (j:=104) (by unfold phase center;rw [location];omega)]
    decide
  · rw [same (j:=142) (by unfold phase center;rw [location];omega)]
    decide
  · rw [same (j:=37) (by unfold phase center;rw [location];omega)]
    decide

theorem arrival (g : pulse x k) :
    aPin x k=true ∧ bPin x k=true ∧ cPin x k=true := by
  have a := (Wave.run g (46+286*k)).2
  have b := (Wave.run g (47+286*k)).2
  have c := (Wave.run g (48+286*k)).2
  rw [show (0+(46+286*k))%26=20 by omega,
      show center (board k) (0+(46+286*k))=129 by unfold center;rw [location];omega] at a
  rw [show (0+(47+286*k))%26=21 by omega,
      show center (board k) (0+(47+286*k))=129 by unfold center;rw [location];omega] at b
  rw [show (0+(48+286*k))%26=22 by omega,
      show center (board k) (0+(48+286*k))=128 by unfold center;rw [location];omega] at c
  have v : ∀z : Fin 32,(flight 20).testBit z.val=true → z.val.testBit 2=true := by decide
  have u : ∀z : Fin 32,(flight 21).testBit z.val=true → z.val.testBit 1=true := by decide
  have w : ∀z : Fin 32,(flight 22).testBit z.val=true → z.val.testBit 1=true := by decide
  have p := v ⟨_,short (run x (46+286*k)) 129 5⟩ a
  have q := u ⟨_,short (run x (47+286*k)) 129 5⟩ b
  have s := w ⟨_,short (run x (48+286*k)) 128 5⟩ c
  simp only [word_bit _ _ (show 2<5 by decide),word_bit _ _ (show 1<5 by decide)] at p q s
  exact ⟨p,q,s⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nine
