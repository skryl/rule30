import Rule30.HiddenTileSweepPartial

/-! Even a shortfall preserves the comparison clock through all
but 170 times the shortfall, less a final 136 protected ticks. -/
namespace Rule30.HiddenTile.Sweep
open Ruler (frame)
open Curtain (Linked clockPair time port pieces part line shape layout Printed entry size)
open Restart (Bits)
open Pace Pace.Piece

def loss (k : Nat) := 170*k-136
def upto (k n : Nat) := time k n-loss k

variable {x : Row} {k t : Nat} {w : Bits}

theorem total (k n : Nat) : upto k n+loss k=time k n := by
  unfold upto loss time
  omega

theorem common (a : Linked x k w)
    (ht : t<time k w.length-loss (k-w.count true)) :
    Strip (frame x t) (port k w.length) 2 (clockPair t) := by
  obtain ⟨y,p,h⟩ := a
  let bs := line k w++[middle,middle]
  have z : pieces k w=bs++[middle] := by
    unfold bs pieces
    rw [List.append_assoc]
    rfl
  rw [z] at p
  have e : entry (size w.length)-↑(width bs)=port k w.length+2 := by
    have q := (layout k w).1
    rw [show width bs=width (line k w)+156 by unfold bs;rw [width_append];rfl]
    omega
  have q : Pace.offset bs%17=0 := by
    unfold bs
    rw [offset_append,show Pace.offset [middle,middle]=0 by decide,Nat.add_zero]
    exact (shape w (17*k)).2.2
  have g : t<ticks bs := by
    unfold bs line
    rw [ticks_append,(shape w (17*k)).2.1,show ticks [middle,middle]=136 by decide]
    unfold time loss at ht
    omega
  obtain ⟨j,u,r,f,b,_,v⟩ := p.hot.slice t g
  have y0 := f.endOf.phase_eq (q:=t) (by omega)
  rw [b,e] at y0
  intro i hi
  have low := Balance.lowBits ⟨t%17,by omega⟩ ⟨i,by omega⟩
  dsimp only [body,lane] at low
  rw [Nat.mod_mod,clock_mod,if_pos hi] at low
  rw [Ruler.same h _ _ (by omega),
      show port k w.length+↑i=port k w.length+2-↑(span middle)+↑(76+i) by
        change _=port k w.length+2-↑(78:Nat)+_;omega,
      y0.1 _ (by change 76+i<78;omega),body,low,clockPair,Nat.testBit_shiftRight,
      show ((↑i-2:Int)%26).toNat=24+i by omega]

theorem shared (a : Linked x k w) (ht : t<upto k w.length) :
    Strip (frame x t) (port k w.length) 2 (clockPair t) := by
  apply common a
  unfold upto loss at *
  omega

end Rule30.HiddenTile.Sweep
