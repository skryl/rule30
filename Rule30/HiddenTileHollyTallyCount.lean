import Rule30.HiddenTileHollyTallyClock

/-! An exact popcount modulo eight, including literal pin intervention.
The input stream is preloaded. No writes are needed on the actual orbit. -/
namespace Rule30.HiddenTile.Holly.Home.Tally

def tally (p : Program) (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => tally p n k + (p (n+k)).toNat

def total (p : Program) (n : Nat) (i : Value) (k : Nat) :=
  (count i+tally p n k)%8

def display (x : Row) (k : Nat) :=
  4*(!orbit x k 4).toNat+2*(orbit x k 6).toNat+(orbit x k 7).toNat

def pin (x : Row) (k : Nat) := run x (period*k+64389) 2371
def resumeEdit (x : Row) (k : Nat) (v : Bool) := run (change x k v) 5148

variable {x : Row} {i : Value} {p : Program} {n : Nat}

theorem equation (p : Program) (n : Nat) (i : Value) (k : Nat) :
    count (state (maps p) n i k)=total p n i k := by
  unfold total
  induction k with
  | zero => rw [state,tally];unfold count;omega
  | succ k ih =>
    rw [state,tally]
    unfold maps next count
    unfold maps next count at ih
    dsimp only
    omega

theorem Ready.sum (g : Ready x p n i) (k : Nat) :
    display x k=total p n i k ∧ pin x k=p (n+k) := by
  have h := Packet.cells (g.after k)
  constructor
  · rw [display,h.1,h.2.1,h.2.2,←equation]
    exact (by decide : ∀u : Value,
      4*(!(u.val.testBit 2)).toNat+2*(u.val.testBit 1).toNat+
      (u.val.testBit 0).toNat=count u) _
  rw [pin,run_add]
  exact (g.after k).round.pin

theorem zero_iff (p : Program) (n : Nat) (i : Value) (k : Nat) :
    state (maps p) n i k=4 ↔ total p n i k=0 := by
  rw [←equation]
  exact (by decide : ∀u : Value,u=4 ↔ count u=0) _

theorem Ready.report (g : Ready x p n i) (t : Nat) :
    (found x t ↔ ∃k,t=anchor k ∧ total p n i k=0) ∧
    (detector.fires (run x t) ↔ ∃k,t=anchor k ∧ total p n i k=0) := by
  simp only [g.vertical,g.spatial,zero_iff,true_and]

theorem Ready.edit (g : Ready x p n i) (k : Nat) (v : Bool) (r : Nat) :
    display (resumeEdit x k v) r=(count i+tally p n k+v.toNat+tally p (n+k+1) r)%8 ∧
    pin (resumeEdit x k v) r=p (n+k+1+r) := by
  obtain ⟨a,b⟩ := (g.write k v).sum r
  refine ⟨a.trans ?_,b⟩
  have e := equation p n i k
  unfold total at *
  unfold next count
  unfold count at e
  dsimp only
  omega

def ones : Program := fun _ => true

theorem tallyOnes (n k : Nat) : tally ones n k=k := by
  induction k with
  | zero => rfl
  | succ k h => rw [tally,h];rfl

theorem Ready.dates (g : Ready x ones n i) (t : Nat) :
    found x t ↔ ∃k,t=anchor k ∧ (count i+k)%8=0 := by
  simp only [(g.report t).1,total,tallyOnes]

theorem Ready.lost (g : Ready x ones n i) (k t : Nat) :
    found (resumeEdit x k false) t ↔ ∃r,t=anchor r ∧ (count i+k+r)%8=0 := by
  have a := (g.write k false).dates t
  have b : count (next false (state (maps ones) n i k))=(count i+k)%8 := by
    have e := equation ones n i k
    rw [total,tallyOnes] at e
    rw [←e]
    exact (by decide : ∀u : Value,count (next false u)=count u) _
  rw [b] at a
  simp only [resumeEdit,a,Nat.mod_add_mod]

theorem independent (y : Row) (a b : Bool) (j : Int) (l : j<0) (r : j≠ -5) :
    batch (second a) y j = batch (second b) y j := by
  have h := emit (v:=a) (y:=y) (Holly.packed (gate a y) 0)
  rw [←h.base j l,←(h.set b).base j l,Hub.replace,if_neg r]

theorem four (i : Value) (a : Bool) (y : Row) :
    ∃x : Row,Round x i a y ∧ run x 64389 2371=a ∧
    run x 64389 2380=(routeIn i).val.testBit 2 ∧
    run x 64389 2382=(routeIn i).val.testBit 1 ∧
    run x 64389 2383=(routeIn i).val.testBit 0 ∧
    ∀v : Bool,Packet (run (Hub.replace (run x 64389) 2371 v) 5148) y (next v i) := by
  let x := pack (circuit a y) i
  have h : Round x i a y := Holly.packed _ _
  obtain ⟨_,e,f,g⟩ := h.contact.pins
  exact ⟨x,h,h.pin,e,f,g,h.write⟩

theorem distinctCodes (a b : Value) : routeIn a=routeIn b ↔ a=b := by
  decide +revert +kernel

end Rule30.HiddenTile.Holly.Home.Tally
