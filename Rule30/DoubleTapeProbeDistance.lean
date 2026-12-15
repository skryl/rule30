import Rule30.DoubleTapeProbe
import Rule30.DoubleTapeStridePair

/-! Shift the eastern stock by sixteen sites relative to the trit.
At expiry the marker is at site 14, so the probe reads the XOR of
the stored bit and the zero test. All continuation above the east
marker and all material below the trit remain free. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance
open Ruler Receiver.Wave.Dispatch Stride.Echo
open Rule30.Plan.Packed (pack pack_bit pack_lt)
set_option Elab.async false

def header (p : Bool) := 3415+4096*p.toNat
def seed (p : Bool) : Row := fun i =>
  if i<11 then (header p).testBit (i+2).toNat else stock 0 (i-16)
def high (x : Row) : Row := fun i => if i< -5 then stock 0 i else x (i+16)
def index (n : Nat) : Int := 14+58176*n
def duration (n : Nat) : Nat := 64640*n
def Stored (x : Row) (p : Bool) (n : Nat) :=
  Fits x (-2) 13 (header p) ∧ Flight (high x) (64*n)
def row (y : Row) (p : Bool) (n : Nat) : Row := fun i =>
  if i< -2 then y i else if i<11 then seed p i else target (64*n) (i-16)

variable {x y : Row} {p : Bool} {m n : Nat}

theorem row.stored (y : Row) (p : Bool) (n : Nat) : Stored (row y p n) p n := by
  refine ⟨?_,?_⟩
  · intro j hj
    rw [row,if_neg (by omega),if_pos (by omega),seed,if_pos (by omega),
      show (-2+↑j+2:Int).toNat=j by omega]
  have e : high (row y p n)=target (64*n) := by
    funext j
    rw [high]
    split
    · rw [target,if_neg (by unfold point;omega)]
    rw [row,if_neg (by omega),if_neg (by omega),Int.add_sub_cancel]
  rw [e]
  exact target.flight _

theorem row.tail (y : Row) (p : Bool) (n : Nat) (i : Int) (hi : 11≤i) :
    row y p n i=(stock 0 (i-16) ^^ decide (i=index n)) := by
  rw [row,if_neg (by omega),if_neg (by omega),target.toggle]
  simp only [show (i-16=point (64*n))↔i=index n by unfold point index;omega]

theorem row.single (y : Row) (n : Nat) (j : Int) :
    row y false n j≠row y true n j ↔ j=10 := by
  by_cases lo : j< -2
  · simp [row,lo,show j≠10 by omega]
  by_cases hi : 11≤j
  · simp [row.tail _ _ _ _ hi,show j≠10 by omega]
  rw [row,row,if_neg lo,if_neg lo,if_pos (by omega),if_pos (by omega),seed,seed,
    if_pos (by omega),if_pos (by omega)]
  have f (i : Fin 13) :
      (header false).testBit i.val≠(header true).testBit i.val ↔ i.val=12 :=
    by decide +revert +kernel
  rw [f ⟨(j+2).toNat,by omega⟩]
  dsimp;omega

theorem Stored.bit (h : Stored x p n) : x 10=p :=
  (h.1 12 (by decide)).trans (by cases p <;> decide)

theorem Stored.zero (h : Stored x p n) : x 14=decide (n≠0) ∧ x 15=true := by
  by_cases z : n=0
  · subst n
    exact ⟨(h.2.2.1.1 3 (by decide)).trans (by decide),
      (h.2.2.1.1 4 (by decide)).trans (by decide)⟩
  rw [decide_eq_true z]
  have a := Lane.early h.2 (-2) (by unfold point;omega)
  have b := Lane.early h.2 (-1) (by unfold point;omega)
  exact ⟨a.trans (by decide),b.trans (by decide)⟩

private def loaded (p : Bool) (z : Bool) (w : Fin 128) : Nat :=
  header p ||| ((if z then 17 ||| (w.val <<< 5) else 2745) <<< 13)

private theorem placed (h : Stored x p n) :
    ∃ w, Fits x (-2) 25 (loaded p (decide (n=0)) w) := by
  by_cases z : n=0
  · subst n
    let w := pack (fun i => x (16+i)) 7
    have a : Fits x 11 5 17 := by
      intro i hi
      have u := h.2.2.1.1 i hi
      change high x (-5+↑i)=_ at u
      rwa [high,if_neg (by omega),show -5+↑i+16=11+(i:Int) by omega] at u
    have b : Fits x 16 7 w := by
      intro i hi
      rw [show w=pack (fun i => x (16+i)) 7 by rfl,pack_bit,decide_eq_true hi,Bool.true_and]
    exact ⟨⟨w,pack_lt ..⟩,h.1.join (a.join b (by decide)) (by cases p <;> decide)⟩
  have a : Fits x 11 12 2745 := by
    intro i hi
    have v := Lane.early h.2 (-5+i) (by unfold point;omega)
    have e (j : Fin 12) : stock 0 (-5+j.val)=(2745:Nat).testBit j.val :=
      by decide +revert +kernel
    rw [high,if_neg (by omega),show -5+↑i+16=11+(i:Int) by omega] at v
    exact v.trans (e ⟨i,hi⟩)
  rw [decide_eq_false z]
  exact ⟨0,h.1.join a (by cases p <;> decide)⟩

set_option maxHeartbeats 2000000 in
private theorem check (p z : Bool) (w : Fin 128) :
    LowEq (loaded p z w) 3415 12 ∧ LowEq (evolve (loaded p z w) 9) 8 4 ∧
    (evolve (loaded p z w) 11).testBit 2=(p ^^ z) := by
  decide +revert +kernel

theorem Stored.probe (h : Stored x p n) :
    Mode x 1 ∧ sample x=(p ^^ decide (n=0)) := by
  obtain ⟨w,f⟩ := placed h
  obtain ⟨a,b,c⟩ := check p (decide (n=0)) w
  refine ⟨⟨fun i hi => (f i (by change i<12 at hi;omega)).trans (a.read i hi),?_⟩,?_⟩
  · intro i hi
    have lt : i<4 := hi
    exact (Receiver.Wave.Dispatch.read f 9 i (by omega)).trans (b.read i lt)
  exact (Receiver.Wave.Dispatch.read f 11 2 (by decide)).trans c

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance
