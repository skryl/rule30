import Rule30.DoubleTapeProbeDistance

/-! The emitter is a literal 13-bit word above arbitrary material.
On every return its period-101 tail restores the local header. The
east-facing marker is then closer by 58176 sites in the emitter's
frame. The argument stops at expiry and uses no future command. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance
open Ruler Receiver.Wave.Dispatch Stride.Echo
open Rule30.Plan.Packed (pack pack_bit pack_lt)
set_option Elab.async false

variable {x y : Row} {p : Bool} {m n t : Nat}

private def tile := pack (fun i => stock 0 (-5+i)) 101
private def tiles : Nat → Nat
  | 0 => 0
  | n+1 => tile ||| (tiles n <<< 101)
private def first (p : Bool) := pack (fun i => seed p i) 11
def eastBlock (p : Bool) := first p ||| (tiles 64 <<< 11)

private theorem tiles.stocked (p : Bool) (n k : Nat) :
    Fits (seed p) (11+101*(k:Int)) (101*n) (tiles n) := by
  induction n generalizing k with
  | zero => intro i hi;omega
  | succ n ih =>
    have a : Fits (seed p) (11+101*(k:Int)) 101 tile := by
      intro i hi
      rw [tile,pack_bit,decide_eq_true hi,Bool.true_and,seed,if_neg (by omega),stock,stock]
      exact bit.same (by omega)
    have b := ih (k+1)
    rw [show 11+101*↑(k+1:Nat)=(11+101*(k:Int))+↑(101:Nat) by omega] at b
    rw [show 101*(n+1)=101+101*n by omega]
    exact a.join b (pack_lt _ _)

theorem eastBlock.fits (p : Bool) : Fits (seed p) 0 (11+2*3232) (eastBlock p) := by
  have a : Fits (seed p) 0 11 (first p) := by
    intro i hi
    rw [first,pack_bit,decide_eq_true hi,Bool.true_and,Int.zero_add]
  exact a.join (tiles.stocked p 64 0) (pack_lt _ _)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem period (p : Bool) : LowEq (evolve (eastBlock p) 3232) (eastBlock p) 11 := by
  decide +revert +kernel

theorem seed.short (p : Bool) : Returns (seed p) 0 3232 := by
  intro i lo
  by_cases hi : 11≤i
  · have same (j : Int) (hj : 11≤j) : seed p j=shift (stock 0) (-16) j := by
      rw [seed,if_neg (by omega),shift];rfl
    rw [Ruler.same same _ _ hi,move,phase,same i hi,shift,shift,stock,stock]
    exact bit.same (by omega)
  have f := eastBlock.fits p
  have v := (Receiver.Wave.Dispatch.read f 3232 i.toNat (by omega)).trans
    (((period p).read _ (by omega)).trans (f _ (by omega)).symm)
  rwa [show (0:Int)+↑i.toNat=i by omega] at v

theorem seed.recover (p : Bool) (n : Nat) : Returns (seed p) (-2) (duration n) := by
  have h := ((seed.short p).deep 2).repeatAt (5*n) 0
  rwa [Nat.add_zero,Ruler.origin,show 3232*2^2*(5*n)=duration n by unfold duration;omega] at h

theorem high.evolve (x : Row) (t : Nat) (j : Int) (lo : -5≤j) :
    frame (high x) t j=frame x t (j+16) := by
  have a (i : Int) (hi : -5≤i) : high x i=shift x 16 i := if_neg (by omega)
  rw [Ruler.same a _ _ lo,move,shift]

theorem stock.restore (m : Nat) (i : Int) : stock (duration m) i=stock 0 i := by
  rw [stock,stock]
  exact bit.same (by unfold duration;omega)

theorem Stored.travel (h : Stored x p n) (le : m≤n) :
    Lane .right (frame (high x) (duration m)) (duration m) (point (64*(n-m))-3) ∧
    Clean (high x) 0 (duration m) (point (64*(n-m))-3) := by
  have a := Lane.right h.2 (6464*m)
  rwa [show 10*(6464*m)=duration m by unfold duration;omega,
    Nat.zero_add,show point (64*n)-3-9*↑(6464*m:Nat)=point (64*(n-m))-3 by
      unfold point;omega] at a

theorem Stored.east (h : Stored x p n) (le : m≤n) :
    Flight (high (frame x (duration m))) (64*(n-m)) := by
  have a := (h.travel le).1
  refine ⟨(target.flight _).1,Stride.head ?_,?_⟩
  · intro i hi
    have f := a.2.1.1 i hi
    rw [high.evolve _ _ _ (by unfold point;omega)] at f
    rw [high,if_neg (by unfold point;omega)]
    exact f
  intro i hi
  rw [Bool.false_and,Bool.xor_false,high]
  split
  · rfl
  rw [←high.evolve _ _ _ (by omega),a.early _ hi,stock.restore]

def clearEast (x : Row) : Row := fun i => if i<11 then x i else stock 0 (i-16)

theorem Stored.west (h : Stored x p n) (le : m≤n) (u : Nat) (lt : u≤duration m)
    (i : Int) (hi : i<11) : frame x u i=frame (clearEast x) u i := by
  apply Stride.clear (j:=11) (t:=duration m) (y:=clearEast x)
    (fun _ l => (if_pos l).symm) _ u lt i hi
  intro s hs j a b
  have v := (h.travel le).2 s hs (j-16) (by unfold point;omega)
  have g (k : Int) (lo : 11≤k) : clearEast x k=shift (stock 0) (-16) k :=
    if_neg (by omega)
  rw [Ruler.same g _ _ a,move,shift,phase]
  rwa [high.evolve _ _ _ (by omega),Int.sub_add_cancel] at v

theorem Stored.local (h : Stored x p n) (le : m≤n) :
    Fits (frame x (duration m)) (-2) 13 (header p) := by
  have e (j : Int) (lo : -2≤j) : clearEast x j=seed p j := by
    rw [clearEast,seed]
    split
    · have v := h.1 (j+2).toNat (by omega)
      rwa [show (-2:Int)+↑(j+2).toNat=j by omega] at v
    rfl
  intro j hi
  rw [h.west le _ (Nat.le_refl _) _ (by omega),Ruler.same e _ _ (by omega),
    seed.recover p m _ (by omega),←e _ (by omega),clearEast,if_pos (by omega)]
  exact h.1 _ hi

theorem Stored.advance (h : Stored x p n) (le : m≤n) :
    Stored (frame x (duration m)) p (n-m) :=
  ⟨h.local le,h.east le⟩

theorem Stored.tick (h : Stored x p (n+1)) :
    Stored (frame x 64640) p n := h.advance (m:=1) (by omega)

theorem Stored.read (h : Stored x p n) (le : m≤n) :
    let z := frame x (duration m)
    z 10=p ∧ z 14=decide (m<n) ∧ z 15=true ∧ Mode z 1 ∧
    run x (duration m+11) ↑(duration m+11:Nat)= (p ^^ decide (m=n)) := by
  have a := h.advance le
  have b := a.zero
  have c := a.probe
  simp only [show n-m≠0 ↔ m<n by omega] at b
  simp only [sample,show n-m=0 ↔ m=n by omega] at c
  refine ⟨a.bit,b.1,b.2,c.1,?_⟩
  have r := c.2
  change frame (frame x (duration m)) 11 0=_ at r
  rwa [←Ruler.add,frame,Int.zero_add] at r

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance
