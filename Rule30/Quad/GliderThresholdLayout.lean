import Rule30.Quad.GliderThresholdProgram

/-! Each instruction supplies its own field of raw physical cells.
All other material depends only on the number of fields. -/
namespace Rule30.Quad.Glider.Threshold
open Tally (program)
open Branch (Block)
open Lamp.Block (band prefixOp suffixOp)

def upper (n : Nat) := source (629*n+17)+38
def lower (n : Nat) := low (629*n+17)+1
def mid (n : Nat) := source (629*(2*n)+17)-5048*(592*↑n)
def patch (w : Block) := band (input w) (upper w.length) (lower w.length)

theorem width (w : Block) : (patch w).length=(upper w.length-lower w.length).toNat := by
  simp [patch,band]

theorem cell (w : Block) (i : Nat) (e : i<(patch w).length) :
    (patch w)[i]=input w (upper w.length-1-↑i) := by
  unfold patch band
  rw [List.getElem_map,List.getElem_range]

theorem outside (w : Block) (k : Int) :
    (k<lower w.length → input w k=Lamp.left k) ∧ (upper w.length≤k → input w k=false) :=
  ⟨fun e => (phases w k).1 (by unfold lower at e;omega),(phases w k).2⟩

private def opIndex (n : Nat) (k : Int) := ((-1-(k-source n)).toNat/2524)/2

private theorem localBit (w v : Block) (e : w.length=v.length) (k : Int)
    (g : program w (opIndex w.length k)=program v (opIndex w.length k)) :
    seed w k=seed v k := by
  unfold seed Courier.paste bottom top Tally.seed Tally.road Tally.deck
  rw [←e]
  unfold opIndex at g
  dsimp only
  rw [g]

private def trailer (w : Block) (n : Nat) := expand w ++ [.dec,.dec] ++ List.replicate (37*n+15) pause

private theorem combine (w v : Block) (n : Nat) (e : n=w.length+v.length) :
    code (w++v)=expand w++trailer v n := by
  simp only [code,body,expand_append,trailer,List.length_append,List.append_assoc,e]

theorem sameAbove (u v y : Block) (n : Nat)
    (h : u.length=n) (e : v.length=n) (g : y.length=n)
    (k : Int) (b : mid n≤k) : input (u++v) k=input (u++y) k := by
  by_cases zero : n=0
  · have v0 : v=[] := List.eq_nil_of_length_eq_zero (by omega)
    have y0 : y=[] := List.eq_nil_of_length_eq_zero (by omega)
    rw [v0,y0]
  unfold input
  apply localBit _ _ (by rw [(size _).2,(size _).2,List.length_append,List.length_append,e,g])
  rw [(size _).2,List.length_append,h,e,combine u v (n+n) (by omega),combine u y (n+n) (by omega)]
  have a : opIndex (629*(n+n)+17) k<(expand u).length := by
    rw [wide];unfold opIndex source;unfold mid source at b;omega
  rw [prefixOp _ _ _ a,prefixOp _ _ _ a]

theorem sameBelow (u v y : Block) (n : Nat)
    (h : u.length=n) (e : v.length=n) (g : y.length=n)
    (k : Int) (b : k<mid n) : input (u++v) k=input (y++v) k := by
  unfold input
  apply localBit _ _ (by rw [(size _).2,(size _).2,List.length_append,List.length_append,h,g])
  rw [(size _).2,List.length_append,h,e,combine u v (n+n) (by omega),combine y v (n+n) (by omega)]
  have a : (expand u).length≤opIndex (629*(n+n)+17) k := by
    rw [wide];unfold opIndex source;unfold mid source at b;omega
  have z : (expand y).length=(expand u).length := by rw [wide,wide,h,g]
  have gy : (expand y).length≤opIndex (629*(n+n)+17) k := by omega
  simp only [suffixOp _ _ _ a,suffixOp _ _ _ gy,z]

def front (n : Nat) (u : Block) :=
  band (input (u++List.replicate n pause)) (upper (2*n)) (mid n)
def rear (n : Nat) (v : Block) :=
  band (input (List.replicate n pause++v)) (mid n) (lower (2*n))

theorem split (u v : Block) (n : Nat) (l : u.length=n) (r : v.length=n) :
    patch (u++v)=front n u++rear n v := by
  have order : lower (2*n)<mid n ∧ mid n<upper (2*n) := by
    unfold lower low time mid upper source;omega
  have len : (u++v).length=2*n := by rw [List.length_append];omega
  apply List.ext_getElem
  · simp [patch,front,rear,band,len];omega
  intro i hi _
  rw [cell _ _ hi,len]
  unfold front rear band
  by_cases e : i<(upper (2*n)-mid n).toNat
  · rw [List.getElem_append_left (by simpa using e),List.getElem_map,List.getElem_range]
    exact sameAbove u v _ n l r (by simp) _ (by omega)
  rw [List.getElem_append_right (by simp;omega),List.getElem_map,List.getElem_range]
  simp only [List.length_map,List.length_range]
  rw [sameBelow u v (List.replicate n pause) n l r (by simp) _ (by omega)]
  apply congrArg (input (List.replicate n pause++v))
  omega

end Rule30.Quad.Glider.Threshold
