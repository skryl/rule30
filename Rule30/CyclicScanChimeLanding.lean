import Rule30.CyclicScanChimeTravel

/-! On ties the column becomes permanently high. On a surplus the final clock strip produces the same nine bits after a fixed delay. -/
namespace Rule30.CyclicScan.Chime
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Difference (Calibrated Lower stop)
variable {x : Row} {k t : Nat} {w : List Bool}

def tieBit (u : Nat) := if u<9 then header 1 u else true

theorem noTie : ∀u : Fin 10, ¬∀s : Fin 9, u.val+s.val≠9 →
    tieBit (u.val+s.val)=signal s.val := by decide +kernel

theorem locked (e : Calibrated x k w) (l : Lower x k w.length)
    (h : w.count true=k) (t : Nat) (a : 10≤t) :
    run x (stop k w.length+t) (-4)=true := by
  have b := Difference.persistent (a:= -4) (by decide)
    (Difference.closed e l h) (t-10) (-4) (by decide)
  rw [show stop k w.length+10+(t-10)=stop k w.length+t by omega] at b
  exact b

theorem pinned (e : Calibrated x k w) (l : Lower x k w.length)
    (h : w.count true=k) (t : Nat) : ¬seen x (stop k w.length+t) := by
  intro b
  by_cases f : 10≤t
  · have u := b ⟨0,by decide⟩
    exact Bool.false_ne_true (u.symm.trans (locked e l h t f))
  apply noTie ⟨t,by omega⟩
  intro s hs
  dsimp only at hs ⊢
  have z := b s
  rw [Nat.add_assoc] at z
  rw [←z,tieBit]
  split
  next a =>
    have r := seamRead (Difference.exactTime e h) (n:=1) (by decide) a
    rw [←Ruler.add,frame,Difference.gate,show (-14:Int)-↑(stop k w.length)+8+2*↑(1:Nat)-
        ↑(t+s.val)+↑(stop k w.length+(t+s.val))= -4 by omega] at r
    exact r.symm
  exact (locked e l h _ (by omega)).symm

def laterBit (u : Nat) :=
  (roll (2^18*body middle 0+Difference.seed) u).testBit (28-u)

theorem checkLate : ∀u : Fin 16,
    (∀s : Fin 9, laterBit (u.val+s.val)=signal s.val) ↔ u.val=15 := by decide +kernel

theorem overshoot (e : Calibrated x k w) (l : Lower x k w.length)
    (h : k<w.count true) (a : t≤15) :
    seen x (stop k w.length+t) ↔ t=15 := by
  have f := join (Difference.strip e l (by omega)) (Difference.overshoot e h) (by decide)
  have z (s : Fin 9) : run x (stop k w.length+t+s.val) (-4)=laterBit (t+s.val) := by
    have r := Difference.history f (t+s.val) (28-(t+s.val)) (by omega)
    rw [←Ruler.add,frame,Difference.gate,
      show (-14:Int)-↑(stop k w.length)-↑(18:Nat)+↑(28-(t+s.val):Nat)+
        ↑(stop k w.length+(t+s.val))= -4 by omega] at r
    rw [Nat.add_assoc]
    exact r
  simp only [seen,z]
  exact checkLate ⟨t,by omega⟩

end Rule30.CyclicScan.Chime
