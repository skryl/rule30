import Rule30.Quad.AmpShield

/-! The unused supply is periodic outside a 506-ray interval.
It gives another copy of itself after eight ticks with the command
moved down fourteen rays. No boundary data need to be injected. -/
namespace Rule30.Quad.Amp
open Ruler Packet Plan.Packed Glider
open Glider.Courier (Below)

def blank : Op := ⟨false,true,false⟩

def tile : Nat := 0x28ff887652c

def wall (j i : Int) := tile.testBit ((i-j)%46).toNat

def phase (t : Nat) := evolve (join 1 46 tile tile) t

def supply : Nat :=
  0x1400104140d507dd990333e0984bb904ffd3b7c6da256a9759cf77310ac0dfd57d55fb2ca904b3a12b971e3ccc13765b4df53054d23333451cc0a3fe21d94b028ff887652c

/-- The two dummy high bits are used only for the stock calculation. -/
def stock (j : Int) : Row := fun i =>
  if i<j-552 then wall j i else (join 1 552 supply 2).testBit (i-(j-552)).toNat

variable {i j : Int} {t : Nat}

theorem wall_period (j i : Int) : wall j (i-46)=wall j i := by
  rw [wall,wall,show (i-46-j)%46=(i-j)%46 by omega]

private theorem chunk (a : (i-j)%46=0) : Has (wall j) i 46 tile := by
  intro k hk
  rw [wall,show ((i+↑k-j)%46).toNat=k by omega]

theorem readPhase (a : (i-j)%46=0) (h : t≤8) :
    Has (frame (wall j) t) i 46 (phase t) :=
  Glider.after ((chunk a).append (chunk (by omega))) t (by omega)

theorem wall_pass (j : Int) : frame (wall j) 8=wall (j-14) := by
  funext k
  let i := k-(k-j)%46
  have a : (i-j)%46=0 := by unfold i;omega
  have b : Has (wall (j-14)) i 46 ((join 1 46 tile tile) >>> 14) := by
    have c := (chunk (i:=i-14) (j:=j-14) (by omega)).append (chunk (by omega))
    intro n hn
    rw [Nat.testBit_shiftRight,c _ (by omega)]
    congr 1;omega
  have e := (readPhase a (Nat.le_refl 8)).replace (Nat.le_refl _)
    (b:=join 1 46 tile tile >>> 14) (by decide +kernel)
  have ok : (k-i).toNat<46 := by unfold i;omega
  have z := (e _ ok).symm.trans (b _ ok)
  rwa [show i+↑(k-i).toNat=k by unfold i;omega] at z

theorem stockHas (j : Int) : Has (stock j) (j-552) 554 (join 1 552 supply 2) := by
  intro i hi
  rw [stock,if_neg (by omega),show (j-552+↑i-(j-552)).toNat=i by omega]

theorem stockBlank (j : Int) : At (stock j) j blank := by
  have e : Has (stock j) (j-14) 14 ((join 1 552 supply 2) >>> 538) := by
    intro i hi
    rw [Nat.testBit_shiftRight,stockHas _ _ (by omega)]
    congr 1;omega
  exact e.replace (Nat.le_refl _) (by decide +kernel)

theorem stockBelow (j : Int) : Below (stock j) (wall j) (j-506) := by
  intro k hk
  by_cases small : k<j-552
  · rw [stock,if_pos small]
  have a := (stockHas j).replace (m:=46) (by decide) (b:=tile) (by decide +kernel)
  have b := chunk (i:=j-552) (j:=j) (by omega)
  have h := (a (k-(j-552)).toNat (by omega)).symm.trans (b _ (by omega))
  rwa [show j-552+↑(k-(j-552)).toNat=k by omega] at h

theorem stock_pass (j : Int) : Below (frame (stock j) 8) (stock (j-14)) (j-14) := by
  intro k hk
  by_cases small : k<j-552
  · have far : frame (stock j) 8 k=frame (wall j) 8 k :=
      light_cone (fun i _ hi => stockBelow j i (by omega))
    rw [far,wall_pass,stockBelow _ k (by omega)]
  have a := (Glider.after (stockHas j) 8 (m:=538) (by decide)).replace (Nat.le_refl _)
    (b:=supply >>> 14) (by decide +kernel)
  have b : Has (stock (j-14)) (j-552) 538 (supply >>> 14) := by
    have e := (stockHas (j-14)).replace (m:=552) (by decide) (b:=supply) (by decide +kernel)
    intro i hi
    rw [Nat.testBit_shiftRight,e _ (by omega)]
    congr 1;omega
  have h := (a (k-(j-552)).toNat (by omega)).symm.trans (b _ (by omega))
  rwa [show j-552+↑(k-(j-552)).toNat=k by omega] at h

end Rule30.Quad.Amp
