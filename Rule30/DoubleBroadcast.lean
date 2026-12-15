import Rule30.DoubleStored
import Rule30.DoublePeriod

/-!
The sixteen-bit table is never lost. A moving window of 156 cells
and a fixed finite clock suffice to read it on any launch. There is
also a sequence of physical sites, spaced 2^75 apart, where the
sixteen raw bits reappear indefinitely in the ordinary forward run.
-/
namespace Rule30.Double.Stored
open Mask Ruler

def period : Nat := 2^75

variable (m : Table) (s : State)

/-- Every ray within 128 sites behind the 28-cell port has a common
period. The time degree bound buys two rays per clock doubling. -/
theorem cycle (t : Nat) (j : Int) (l : (stored m).position m s-128≤j) :
    frame (install m s) (t+period) j=frame (install m s) t j :=
  Mask.cycle m s ((stored m).controller m s) 64 (by decide) t j l

theorem cycles (k t : Nat) (j : Int) (l : (stored m).position m s-128≤j) :
    frame (install m s) (t+period*k) j=frame (install m s) t j := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,cycle m s _ j l,ih]

/-- At each sufficiently late site period*k, read the mask high bit
first, one field every eight ticks. The last field arrives 155 ticks
after the right edge first reaches that site. -/
theorem broadcast (i : Fin 16) (k t : Nat)
    (ht : (t:Int)+(stored m).edge m s+8*i.val=155+↑(period*k:Nat)) :
    run (install m s) t (period*k:Nat)=m i := by
  let a := (stored m).origin m s-2
  let u := atTime m s a
  let d := 176-8*i.val
  have h := congrFun (mask m s) i
  rw [readMask,install,Compiler.first_edge,Compiler.recover] at h
  have g : run (install m u) d 0=m i := h
  have p : (stored m).position m u= -48 := by
    unfold u a
    rw [Compiler.position_atTime,Compiler.position,
      show (stored m).panel.extra+(stored m).panel.low=0 by rfl]
    omega
  have r := cycles m u k d (-↑d) (by rw [p];unfold d;omega)
  rw [frame,frame,show -(d:Int)+↑(d+period*k:Nat)=↑(period*k:Nat) by omega,
    show -(d:Int)+↑d=0 by omega,g] at r
  have b : 64*a+↑(d+period*k:Nat)=↑t := by
    unfold Compiler.edge Compiler.position at ht
    rw [show (stored m).panel.extra+(stored m).panel.low=0 by rfl] at ht
    unfold a d
    omega
  rw [install,show u=atTime m s a by rfl,Compiler.install_atTime,world.after,
    show 64*a-64*last m s+↑(d+period*k:Nat)=64* -last m s+↑t by omega,
    ← world.after] at r
  exact r

theorem arbitrarily_late (bound : Nat) :
    ∃ k : Nat, bound≤period*k ∧ ∀ i : Fin 16, ∃ t : Nat, bound≤t ∧
      (t:Int)+(stored m).edge m s+8*i.val=155+↑(period*k:Nat) ∧
      run (install m s) t (period*k:Nat)=m i := by
  let r := (stored m).edge m s
  let k := bound+r.toNat
  have e : k≤period*k := Nat.le_mul_of_pos_left k (by decide)
  refine ⟨k,by unfold k at *;omega,?_⟩
  intro i
  let t := (155+↑(period*k:Nat)-r-8*i.val).toNat
  have h : (t:Int)+(stored m).edge m s+8*i.val=155+↑(period*k:Nat) := by
    change ↑t+r+_=_
    unfold t
    unfold k at *
    omega
  exact ⟨t,by unfold k at *;unfold t;omega,h,broadcast m s i k t h⟩

/-- An explicit finite decoder. The bound on the clock is large. The
signed decoder in DoubleStored works with the actual edge directly. -/
def clock (r : Int) : Fin period :=
  ⟨(r%↑period).toNat,by unfold period;omega⟩

def wait (p : Fin period) (i : Fin 16) :=
  ((155-(p.val:Int)-8*i.val)%↑period).toNat

def window (x : Row) (r : Int) : Fin 156 → Bool := fun i => x (r-i.val)

def pad (v : Fin 156 → Bool) : Row := fun j =>
  if h : -155≤j ∧ j≤0 then v ⟨(-j).toNat,by omega⟩ else false

def finiteRead (p : Fin period) (v : Fin 156 → Bool) : Table := fun i =>
  frame (pad v) (wait p i) (-155+8*i.val)

private theorem physical_time (i : Fin 16) (t k : Nat)
    (ht : (t:Int)+(stored m).edge m s+8*i.val=155+↑(period*k:Nat)) :
    t=wait (clock ((stored m).edge m s)) i+period*(t/period) := by
  simp only [clock,wait,period] at *
  omega

theorem finite :
    finiteRead (clock ((stored m).edge m s)) (window (install m s) ((stored m).edge m s))=m := by
  let x := install m s
  let r := (stored m).edge m s
  have h : ∀ j≥(-155:Int), pad (window x r) j=(fun j => x (j+r)) j := by
    intro j hj
    by_cases l : j≤0
    · rw [pad,dif_pos ⟨hj,l⟩,window]
      dsimp only
      rw [show r-↑(-j).toNat=j+r by omega]
    rw [pad,dif_neg (by omega)]
    exact ((stored m).rightmost m s |>.2 (j+r) (by unfold r;omega)).symm
  obtain ⟨k,_,a⟩ := arbitrarily_late m s 0
  funext i
  obtain ⟨t,_,e,v⟩ := a i
  let u := wait (clock r) i
  have b : frame (pad (window x r)) u (-155+8*i.val)=frame x u (r-155+8*i.val) := by
    rw [same h u _ (by omega),frame,frame,Rotor.Front.Pair.Compass.Switch.translate,
      show -155+8*(i.val:Int)+↑u+r=r-155+8*↑i.val+↑u by omega]
  have g : frame (install m s) t (r-155+8*i.val)=m i := by
    rw [frame,show r-155+8*↑i.val+↑t=↑(period*k:Nat) by unfold r;omega]
    exact v
  rw [physical_time m s i t k e,cycles m s _ _ _ (by unfold r Compiler.edge;omega)] at g
  exact b.trans g

end Rule30.Double.Stored
