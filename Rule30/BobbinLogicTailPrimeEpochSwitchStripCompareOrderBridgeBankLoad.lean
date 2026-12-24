import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankDial

/-! The meeting point is chosen to coincide with the requested
tap. A single spatial translation fixes the carrier phase for every
rank and every source program. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
open Carrier (Agree ray background)

def displacement (t n : Nat) : Int := 2*↑t-(↑(tap n)-1)

def target (t n : Nat) (w : Nat → Bool) :=
  shift (ray seed (phase t n w)) (↑(tap n)-1)

def row (c : Channel) (x : Row) (n : Nat) (w : Nat → Bool) :=
  shift (join c.before (target c.time n w) c.time x c.distance) (displacement c.time n)

def installed (y : Row) (t n : Nat) (w : Nat → Bool) (q : Bool) :=
  Agree (↑(tap n)-1) (ray y t) (ray seed (phase t n w)) ∧
    ray y t (tap n)=q ∧ ray y t (↑(tap n)+1)=true

theorem load {x : Row} {c : Channel} {q : Bool} (h : c.receives x q)
    (n : Nat) (w : Nat → Bool) : installed (row c x n w) c.time n w q := by
  have g := transfer h.1 h.2 (target c.time n w)
  obtain ⟨a,b,d⟩ := g
  rw [scan] at b d
  dsimp only [Prod.fst,Prod.snd] at b d
  rw [installed,row,translate]
  refine ⟨?_,?_,?_⟩
  · intro i l
    have f := a (i-(↑(tap n)-1)) (by omega)
    rw [east,shift,target,shift,show ↑(tap n)-1+(i-(↑(tap n)-1))=i by omega] at f
    rw [shift,displacement,show (2:Int)*↑c.time-(↑(tap n)-1)+↑i=
      2*↑c.time+(i-(↑(tap n)-1)) by omega]
    exact f
  · rw [shift,displacement,show (2:Int)*↑c.time-(↑(tap n)-1)+↑(tap n)=2*↑c.time+1 by omega]
    exact b
  rw [shift,displacement,show (2:Int)*↑c.time-(↑(tap n)-1)+(↑(tap n)+1)=2*↑c.time+2 by omega]
  exact d

theorem lower {y : Row} {t n : Nat} {w : Nat → Bool} {q : Bool}
    (h : installed y t n w q) (i : Nat) (l : i<n) : ray y t (tap i)=w i := by
  have g := taller defect l
  exact (h.1 _ (by unfold tap;omega)).trans (loaded t n w i l)

private theorem past {y : Row} {k : Nat} (t : Nat)
    (h : Commands.Tail (ray y t) k t) : Commands.Tail y (k+t) 0 := by
  induction t generalizing k with
  | zero => rw [show ray y 0=y by funext i;simp [ray,Rule30.run]] at h;exact h
  | succ t ih =>
    rw [Carrier.add] at h
    rw [show k+(t+1)=k+1+t by omega]
    exact ih (Commands.restore h)

theorem west {y : Row} {t n : Nat} {w : Nat → Bool} {q : Bool}
    (h : installed y t n w q) (i : Int) (l : i≤ -28*↑t) : y i=background i := by
  have m : 1<tap n := inside defect _
  have a : Commands.Tail (ray y t) 0 t := by
    intro j b
    rw [h.1 _ (by omega),defect.1.after _ _ (by omega),aligned]
    rfl
  have b := past t a (-i).toNat (by omega)
  simpa only [Commands.edge,ray,Int.natCast_zero,Int.sub_zero,Rule30.run,
    show -↑(-i).toNat=i by omega] using b

theorem copy (c : Channel) (x : Row) (n : Nat) (w : Nat → Bool) (j : Int)
    (l : 0<displacement c.time n+j) :
    row c x n w j=x (displacement c.time n+j-c.distance) := by
  rw [row,shift,join,if_neg (by omega)]

theorem eastBlank {x : Row} {b : Int} (h : ∀j : Int,b<j → x j=false)
    (c : Channel) (n : Nat) (w : Nat → Bool) (i : Int)
    (l : max 0 (c.distance+b)-displacement c.time n<i) : row c x n w i=false := by
  rw [copy _ _ _ _ _ (by omega),h _ (by omega)]

theorem independent (c : Channel) (x y : Row) (n : Nat) (w : Nat → Bool) :
    Agree (-displacement c.time n) (row c x n w) (row c y n w) := by
  intro i l
  rw [row,row,shift,shift,join,join,if_pos (by omega),if_pos (by omega)]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
