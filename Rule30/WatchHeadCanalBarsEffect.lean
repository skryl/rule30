import Rule30.WatchHeadCanalBarsRaw

/-! Every single literal comparator edit is evaluated on the
actual evolving board. In particular a veto has a unique trial
at which a one-cell rescue is possible. -/
namespace Rule30.SparseTag.Square.Bars
open Cable.Duplex (Response station ticks change valid act Pair Program)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat (pulse)
open Cable.Dual.Guard (Silent)
open Pivot (domain)
set_option maxRecDepth 4500

def board (n : Nat) (xs w : Bits) (k : Nat) := run (physical n xs w) (contact n xs+9*k)
def cell (n b k : Nat) := point n b-7*↑k
def operand (n b k : Nat) (j : Bool) := Cable.Duplex.site (cell n b k) j
def edited (n : Nat) (xs w : Bits) (k : Nat) (j : Bool) :=
  flipCell (board n xs w k) (operand n xs.length k j)

private theorem slip {y : Row} {u v d : Nat} (h : 11∣d) (l : v+d=u)
    (s : Silent y u) : Silent y v := by
  refine ⟨s.1,s.2.1,fun k => ?_⟩
  obtain ⟨r,e⟩ := h
  rw [s.2.2 k,pulse,pulse,show (u+k)%11=(v+k)%11 by omega]

variable (n : Nat) (xs : Bits) {w : Bits} {ps qs : Program} {p : Pair} {k : Nat}

theorem align {y : Row} (j : Nat) (h : Silent y (prepared n xs+j)) :
    Silent y (contact n xs+j) := slip (phase n xs) (by rw [prepared,Nat.add_right_comm]) h

theorem observe (u : domain n w) (d : trials n xs w=ps++p::qs) (s : ps.length=k) :
    let m := cell n xs.length k
    let z := board n xs w k
    Cable.Duplex.read z m=p ∧ z m=(valueAt n xs w && valid ps) ∧ run z 9 (m-7)=act p (z m) := by
  have h := schedule n xs w
  rw [d] at h
  have r := Cable.Duplex.vertical h (above n xs w)
  dsimp only [station,ticks] at r
  rw [s,installedAt,held n xs w u] at r
  have y : board n xs w k=run (sample n xs w) (9*k) := run_add ..
  rw [launchRow n xs w] at y
  rw [←d,←y] at r
  exact r

theorem replace (u : domain n w) (d : trials n xs w=ps++p::qs) (s : ps.length=k) (j : Bool) :
    Response (edited n xs w k j) (contact n xs+9*k)
      (valueAt n xs w && valid (ps++Cable.Duplex.change p j::qs)) := by
  have h := schedule n xs w
  rw [d] at h
  have r := Cable.Duplex.changedResponse h j (above n xs w)
  dsimp only [station,ticks] at r
  rw [s,installedAt,held n xs w u,←d,←launchRow n xs w] at r
  rw [edited,board,run_add]
  exact ⟨r.1,r.2.1,fun e => align n xs _ (r.2.2 e)⟩

theorem blocked (l : k<count n xs) (e : (pair n xs w k).1=(pair n xs w k).2) (j : Bool) :
    Silent (edited n xs w k j) (contact n xs+9*k) := by
  have g := List.take_append_drop k (trials n xs w)
  have v : k<(trials n xs w).length := by rw [length];exact l
  rw [List.drop_eq_getElem_cons v,atTrial n xs w k l] at g
  have h := schedule n xs w
  rw [←g] at h
  have r := Cable.Duplex.kill h e j (above n xs w)
  dsimp only [station,ticks] at r
  rw [List.length_take_of_le (Nat.le_of_lt v),installedAt,g,←launchRow n xs w] at r
  rw [edited,board,run_add]
  exact align n xs _ r

theorem essential (l : k<count n xs) (j : Bool) :
    Silent (edited n xs (intact n) k j) (contact n xs+9*k) := by
  apply blocked n xs l _ j
  rw [usual n xs _ (.inl rfl),diagonal]

variable (i : Nat) (z : Bool) (h : i<n)
include h

theorem veto :
    let m := cell n xs.length (i+1)
    let y := board n xs (defect n i z) (i+1)
    Cable.Duplex.read y m=(false,true) ∧ y m=valueAt n xs (defect n i z) ∧ run y 9 (m-7)=false := by
  have f := observe n xs (.inl (.inr ⟨i,h,z,rfl⟩)) (negativePairs n xs i z h) (long (i+1))
  dsimp only at *
  rw [ok,Bool.and_true] at f
  exact ⟨f.1,f.2.1,by rw [f.2.2,act];simp⟩

theorem rescue (j : Bool) :
    Response (edited n xs (defect n i z) (i+1) j) (contact n xs+9*(i+1))
      (valueAt n xs (defect n i z)) := by
  have r := replace n xs (.inl (.inr ⟨i,h,z,rfl⟩)) (negativePairs n xs i z h) (long (i+1)) j
  rw [answer,show ((Cable.Duplex.change (false,true) j).1 == (Cable.Duplex.change (false,true) j).2)=true by
    cases j <;> rfl,Bool.and_true] at r
  exact r

theorem elsewhere (l : k<count n xs) (a : k≠i+1) (j : Bool) :
    Silent (edited n xs (defect n i z) k j) (contact n xs+9*k) := by
  apply blocked n xs l _ j
  rw [usual n xs _ (.inr ⟨i,h,z,rfl⟩),pointwise n i z h,decide_eq_true a]

end Rule30.SparseTag.Square.Bars
