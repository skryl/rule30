import Rule30.BobbinRelayRailRun

/-!
The five states are distinguished on one forward Rule 30 orbit by a
fixed three-site stencil. The positions and dates depend only on the
instruction count. The middle site alone detects state 4. One separately
tested inversion at the third site always changes the next register.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail
open RingScan
set_option Elab.async false

def width (j : Nat) := 36*j+72
def time (j : Nat) := date (width j) (3*j)
def site (j off : Nat) : Int := ↑(time j)-↑(36*j+off : Nat)

def monitor (x : Row) (j t : Nat) : Bits :=
  (run x t (site j 4),run x t (site j 15),run x t (site j 16))

theorem elapsed (j : Nat) (x : Tape) (i : Nat) (hi : i<width j) :
    time j<time (j+1) ∧ atTime x (time (j+1)-time j) i=passes x 3 i := by
  rw [time,time,show 3*(j+1)=3*j+3 by omega]
  exact Rec.elapsed x _ _ _ _ _ (by unfold width;omega) (by unfold width;omega) hi

theorem order (j : Nat) : time j<time (j+1) := (elapsed j dark 0 (by unfold width;omega)).1

theorem single (x : Tape) (j off : Nat) (h : off<72) :
    run (row x) (time j) (site j off)=passes x (3*j) (36*j+off) := by
  simpa only [atTime,Cascade.frame,Int.zero_add,time,site] using
    observe x (width j) (3*j) (36*j+off) (by unfold width;omega) (by unfold width;omega)

theorem raw (a : State) (f : Program) (j : Nat) :
    monitor (row (seed a f)) j (time j)=bits (value a f j) := by
  rw [monitor,single _ _ _ (by decide),single _ _ _ (by decide),single _ _ _ (by decide)]
  exact (running a f j).1.view

theorem high (a : State) (f : Program) (j : Nat) :
    run (row (seed a f)) (time j) (site j 15)=true ↔ value a f j=4 := by
  have e := congrArg (fun r : Bits => r.2.1) (raw a f j)
  change run _ _ _=(value a f j==4) at e
  rw [e,beq_iff_eq]

theorem operand (a : State) (f : Program) (j : Nat) :
    run (row (seed a f)) (time j) (site j 38)=f j :=
  (single _ _ _ (by decide)).trans (running a f j).instruction

theorem placement (x : Tape) (j off r : Nat) (v : Bool) (hr : r<36) :
    run (Rec.trial (row x) (time j) (site j off) v)
      (time (j+1)-time j) (site (j+1) r)=
      passes (replace (passes x (3*j)) (36*j+off) v) 3 (36*(j+1)+r) := by
  have e (i : Nat) (hi : i<width j) :
      Rec.edited x (36*j+off) (time j) v i =
        replace (passes x (3*j)) (36*j+off) v i := by
    rw [Rec.edited,replace,replace,time,observe _ _ _ _ (by unfold width;omega) hi]
  have l : 36*(j+1)+r<width j := by unfold width;omega
  exact (Rec.placed x (36*j+off) (time j) v (time (j+1)) _
    (Nat.le_of_lt (order j))).symm.trans
    (((elapsed j _ _ l).2).trans (Rec.equalPasses e _ _ l))

theorem placed (x : Tape) (j off : Nat) (v : Bool) :
    monitor (Rec.trial (row x) (time j) (site j off) v) (j+1) (time (j+1)-time j)=
      view (passes (replace (passes x (3*j)) (36*j+off) v) 3) (36*(j+1)) := by
  rw [monitor,placement _ _ _ _ _ (by decide),placement _ _ _ _ _ (by decide),
    placement _ _ _ _ _ (by decide)]
  rfl

theorem control (a : State) (f : Program) (j : Nat) (v : Bool) :
    monitor (Rec.trial (row (seed a f)) (time j) (site j 38) v)
      (j+1) (time (j+1)-time j)=bits (act v (value a f j)) := by
  rw [placed]
  exact ((running a f j).control v).1.view

def intervene (x : Row) (j : Nat) :=
  Rec.trial x (time j) (site j 16) (!run x (time j) (site j 16))

theorem only (x : Row) (j : Nat) (i : Int) :
    intervene x j i≠run x (time j) i ↔ i=site j 16 := by
  by_cases e : i=site j 16
  · subst i;simp [intervene,Rec.trial]
  simp [intervene,Rec.trial,e]

theorem redirected (a : State) (f : Program) (j : Nat) :
    monitor (intervene (row (seed a f)) j) (j+1) (time (j+1)-time j)=
      bits (act (f j) (redirect (value a f j))) := by
  rw [intervene,placed,single _ _ _ (by decide)]
  exact (running a f j).switched.1.view

theorem essential (a : State) (f : Program) (j : Nat) :
    monitor (intervene (row (seed a f)) j) (j+1) (time (j+1)-time j) ≠
      monitor (row (seed a f)) (j+1) (time (j+1)) := by
  rw [redirected,raw,value,value,update,Nat.zero_add]
  intro h
  exact toggled _ (faithful _ _ _ (separate _ _ h))

end Rule30.ForwardLoom.Bobbin.Relay.Rail
