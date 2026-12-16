import Rule30.PentaDifferenceSource
import Rule30.HiddenTileBufferTerminal

/-! Two independent physical masks. Both equal choices are verified
transparent Pace segments. Both other choices launch at tick 153,
with the rest of the upper half-line unrestricted. -/
namespace Rule30.Penta.Slant.Difference
open HiddenTile
open HiddenTile.Pace hiding phase
open HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

def route (b : Bool) : List Piece :=
  if b then [long,long,long,Piece.short,middle,Piece.short] else [long,long,Piece.short,Piece.short,middle,long]
def spacer := route false
def idleStage (b : Bool) := route b ++ spacer

def base := 0x71b9d6bc6e78af150e2118c3884f7b82d3decab4d4b294fd2ca50dac9b9d6b26e7884632e2118cb884632e2118cb884632ead3decab4d4b294fd1ca53f4
def leftMask := 0x18000000000000000000000000000000000000000000000
def rightMask := 0xe00002b76200adc0023894960e25258389496820002a08230000000000000
def patch (p : Pair) :=
  base ^^^ (if p.1 then leftMask else 0) ^^^ (if p.2 then rightMask else 0)

theorem separate : leftMask &&& rightMask=0 ∧ leftMask=2^183+2^184 := by decide +kernel

theorem geometry (b : Bool) :
    Pace.width (route b)=492 ∧ ticks (route b)=425 ∧ Pace.offset (route b)%17=0 := by
  cases b <;> decide +kernel

theorem sizeStage (b : Bool) :
    Pace.width (idleStage b)=984 ∧ ticks (idleStage b)=850 ∧ Pace.offset (idleStage b)%17=0 := by
  cases b <;> decide +kernel

theorem matchPatch (p : Pair) (e : diff p=false) : patch p=Balance.image 0 (route p.1) := by
  rcases p with ⟨_|_,_|_⟩ <;> first | contradiction | decide +kernel

theorem lowGate (p : Pair) :
    (patch p).testBit 184=p.1 ∧ (patch p).testBit 185=false ∧
    (patch p).testBit 186=p.2 ∧ (tick (patch p)).testBit 184=diff p := by
  rcases p with ⟨_|_,_|_⟩ <;> decide +kernel

set_option maxHeartbeats 6500000 in
theorem safe : ∀ x y : Bool, ∀ t : Fin 153,
    roll (patch (x,y)) t.val%4=clock false t.val%4 := by decide +kernel

def key (p : Pair) := if p.1 then 30 else 64

theorem launchCheck (p : Pair) (e : diff p=true) :
    key p<seam.count ∧ seam.width (key p)≤492-2*153 ∧
      roll (patch p) 153 % 2^(seam.width (key p))=seam.value (key p) := by
  rcases p with ⟨_|_,_|_⟩ <;> first | contradiction | decide +kernel

variable {x : Row} {j : Int} {p : Pair}

theorem cone (u : Strip x j 492 (patch p)) (t : Nat) :
    Strip (Ruler.frame x t) j (492-2*t) (roll (patch p) t) := by
  induction t with
  | zero => rw [Ruler.origin];exact u
  | succ t ih =>
    rw [show 492-2*(t+1)=492-2*t-2 by omega]
    exact ih.next

theorem signal (u : Strip x j 492 (patch p)) (e : diff p=true)
    {bs : List Piece} (c : Cold x j 0 bs) :
    Hot (Ruler.frame x 153) j bs ∧ ∀ t≤153, Cold (Ruler.frame x t) j t bs := by
  have untouched (t : Nat) (l : t≤153) : Cold (Ruler.frame x t) j t bs := by
    induction t with
    | zero => rw [Ruler.origin];exact c
    | succ t ih =>
      exact (ih (by omega)).next ((cone u t).trim (by omega) (safe p.1 p.2 ⟨t,l⟩))
  obtain ⟨a,b,d⟩ := launchCheck _ e
  exact ⟨⟨(untouched 153 (by decide)).phase_eq (by decide),key p,a,(cone u _).trim b d⟩,untouched⟩

end Rule30.Penta.Slant.Difference
