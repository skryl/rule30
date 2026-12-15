import Rule30.WatchHeadCanalSquareRaw

/-! The register and both controls are ordinary cells on the same
trajectory. A single edit at any chosen stage has the response of
the corresponding modified list. -/
namespace Rule30.SparseTag.Square.Pivot
open Cable.Duplex (Response station ticks change valid act Pair Program)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Cable.Dual.Guard (Silent)
set_option maxRecDepth 4500

def stage (n : Nat) (w : Bits) (k : Nat) := run (physical n w) (time n+9*k)
def cell (n k : Nat) := point n-7*↑k
def operand (n k : Nat) (j : Bool) := Cable.Duplex.site (cell n k) j
def edited (n : Nat) (w : Bits) (k : Nat) (j : Bool) :=
  flipCell (stage n w k) (operand n k j)

variable (n : Nat) {w : Bits} {ps qs : Program} {p : Pair} {k : Nat}

theorem observe (d : trials n w=ps++p::qs) (s : ps.length=k) :
    let m := cell n k
    let z := stage n w k
    Cable.Duplex.read z m=p ∧ z m=(signal n w && valid ps) ∧ run z 9 (m-7)=act p (z m) := by
  have h := schedule n w
  rw [d] at h
  have r := Cable.Duplex.vertical h (above n w)
  dsimp only [station,ticks] at r
  rw [s,←point,held n w] at r
  have y : stage n w k=run (sample n w) (9*k) := run_add ..
  rw [launchRow n w] at y
  rw [←d,←y] at r
  exact r

theorem replace (d : trials n w=ps++p::qs) (s : ps.length=k) (j : Bool) :
    Response (edited n w k j) (time n+9*k) (signal n w && valid (ps++Cable.Duplex.change p j::qs)) := by
  have h := schedule n w
  rw [d] at h
  have r := Cable.Duplex.changedResponse h j (above n w)
  dsimp only [station,ticks] at r
  rw [s,←point,held n w,←d,←launchRow n w] at r
  rw [edited,stage,run_add]
  exact r

theorem stageControl (w : Bits) (l : k<count n) :
    (trials n w)[k]'(by rw [fits];exact l)=pair n w k := List.getElem_ofFn _

theorem blocked (l : k<count n) (e : (pair n w k).1=(pair n w k).2) (j : Bool) :
    Silent (edited n w k j) (time n+9*k) := by
  have g := List.take_append_drop k (trials n w)
  have v : k<(trials n w).length := by rw [fits];exact l
  rw [List.drop_eq_getElem_cons v,stageControl n w l] at g
  have h := schedule n w
  rw [←g] at h
  have r := Cable.Duplex.kill h e j (above n w)
  dsimp only [station,ticks] at r
  rw [List.length_take_of_le (Nat.le_of_lt v),←point,g,←launchRow n w] at r
  rw [edited,stage,run_add]
  exact r

theorem essential (l : k<count n) (j : Bool) :
    Silent (edited n (intact n) k j) (time n+9*k) := by
  apply blocked n l _ j
  rw [usual n _ (.inl rfl),diagonal]

variable (i : Nat) (z : Bool) (h : i<n)
include h

theorem deleted : trials n (defect n i z)=
    repeatHigh (i+1)++(false,true)::afterBits n (i+1) := by
  rw [same n _ (.inr ⟨i,h,z,rfl⟩),negativePairs n i z h]

theorem veto :
    let m := cell n (i+1)
    let y := stage n (defect n i z) (i+1)
    Cable.Duplex.read y m=(false,true) ∧ y m=signal n (defect n i z) ∧ run y 9 (m-7)=false := by
  have f := observe n (deleted n i z h) (long (i+1))
  dsimp only at *
  rw [ok,Bool.and_true] at f
  exact ⟨f.1,f.2.1,by rw [f.2.2,act];simp⟩

theorem rescue (j : Bool) :
    Response (edited n (defect n i z) (i+1) j) (time n+9*(i+1)) (signal n (defect n i z)) := by
  have r := replace n (deleted n i z h) (long (i+1)) j
  rw [answer,show ((Cable.Duplex.change (false,true) j).1 == (Cable.Duplex.change (false,true) j).2)=true by
    cases j <;> rfl,Bool.and_true] at r
  exact r

theorem elsewhere (l : k<count n) (a : k≠i+1) (j : Bool) :
    Silent (edited n (defect n i z) k j) (time n+9*k) := by
  apply blocked n l _ j
  rw [usual n _ (.inr ⟨i,h,z,rfl⟩),pointwise n i z h,decide_eq_true a]

end Rule30.SparseTag.Square.Pivot
