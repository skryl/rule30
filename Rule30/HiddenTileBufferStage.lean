import Rule30.HiddenTileBufferClock

/-! One autonomous command combines the arriving bit and a
packet. It transmits or erases the result under a local control.
The lower inverse is independent of the live incoming bit. -/
namespace Rule30.HiddenTile.Buffer
open Ruler (frame)
open Pace Pace.Piece
open Restart (under realized)

structure Command where
  data : Bool
  clear : Bool
  deriving DecidableEq

def Command.next (a : Command) (e : Bool) := if a.clear then false else e || a.data

def window (j : Int) (r : Bool) (y : Row) : Row := fun i =>
  if i<j-189 then under (tone r) (j-141) 48 y i
  else (word r).testBit (i-(j-189)).toNat

def paint (j : Int) (a : Command) (y : Row) : Row := fun i =>
  if i<j-906 then under idlePair (j-124) 782 (window j a.clear y) i
  else (Balance.image 0 (line a.data)).testBit (i-(j-906)).toNat

def Ready (x : Row) (j : Int) (e : Bool) (a : Command) (y : Row) :=
  Signal x j e ∧ ∀ i, i<j → x i=paint j a y i

variable {x y : Row} {j : Int} {e : Bool} {a : Command} {t : Nat}

theorem location {m v : Nat} (h : Strip (frame x t) j m v) :
    Strip (run x t) (j+↑t) m v := by
  intro i hi
  rw [show j+↑t+↑i=j+↑i+↑t by omega]
  exact h i hi

theorem place {b : Book} (h : b.On (frame x t) j) : b.On (run x t) (j+↑t) := by
  obtain ⟨i,l,w⟩ := h
  exact ⟨i,l,location w⟩

theorem position (h : Signal (frame x t) j e) : Signal (run x t) (j+↑t) e := by
  have eq (s : Nat) (i : Int) :
      frame (run x t) s (j+↑t+i)=frame (frame x t) s (j+i) := by
    rw [←Ruler.add,frame,frame,←run_add,show j+↑t+i+↑s=j+i+↑(t+s) by omega]
  constructor
  · intro s hs i hi
    rw [eq]
    exact h.1 _ hs i hi
  obtain ⟨i,l,w⟩ := h.2
  refine ⟨i,l,?_⟩
  intro n hn
  rw [eq]
  exact w n hn

theorem Ready.packet (p : Ready x j e a y) :
    Strip x (j-906) 906 (Balance.image 0 (line a.data)) := by
  intro i hi
  rw [p.2 _ (by omega),paint,if_neg (by omega),show (j-906+↑i-(j-906)).toNat=i by omega]

theorem Ready.carry (p : Ready x j e a y) : Carry x j e a.data := by
  refine ⟨p.1,Balance.cold ?_⟩
  rw [show width (line a.data)=906 by cases a.data <;> decide]
  exact p.packet

theorem Ready.lower (p : Ready x j e a y) :
    ∀ i, i<j-124 → run x 782 i=window j a.clear y i := by
  apply realized (d:=782) (t:=0) (c:=idlePair)
  · intro i hi
    rw [run,p.2 _ (by omega),paint,if_pos (by omega)]
  intro t h
  rw [Nat.zero_add,show j-124-↑(782:Nat)-↑(0:Nat)=j-906 by omega]
  exact p.carry.clock h

theorem Ready.loaded (p : Ready x j e a y) :
    Loaded (run x 782) (j-124) a.clear (index e a.data) := by
  have q := place p.carry.arrive
  rw [show j-906+↑(782:Nat)=j-124 by omega] at q
  refine ⟨?_,q⟩
  intro i hi
  rw [p.lower _ (by omega),window,if_neg (by omega),
    show (j-124-65+↑i-(j-189)).toNat=i by omega]

theorem Ready.advance (p : Ready x j e a y) :
    Signal (run x 830) (j-141) (a.next e) ∧ ∀ i, i<j-141 → run x 830 i=y i := by
  have h := p.loaded
  have g := position h.out
  rw [←run_add,show j-124-65+↑(48:Nat)=j-141 by omega,
    show result a.clear (index e a.data)=a.next e by
      obtain ⟨b,r⟩ := a
      cases b <;> cases r <;> cases e <;> rfl] at g
  refine ⟨g,?_⟩
  rw [show 830=782+48 by decide,run_add]
  apply realized (t:=0) (d:=48) (c:=tone a.clear)
  · intro i hi
    rw [run,p.lower _ (by omega),window,if_pos (by omega)]
  intro t ht
  rw [Nat.zero_add,show j-141-↑(48:Nat)-↑(0:Nat)=j-124-65 by omega]
  exact h.pair (by unfold finish;omega)

end Rule30.HiddenTile.Buffer
