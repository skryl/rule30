import Rule30.TrackSpoolSpindleReelBoard

/-!
A fixed-address observation of the padded bank. Widening all lanes
for the subsequent program preserves every observed low and high
tape from Burst. The observer concatenates literal marked bytes.
-/
namespace Rule30.TrackSpool.Spindle.Reel
open HiddenTile.Ivy.Fifo (Word)
open Pass (retained select)
open Ruler (frame)
open DoubleRelay.Bobbin
set_option maxHeartbeats 4000000

def gather (f : Nat → Word) (i : Nat) : Nat → Word
  | 0 => []
  | n+1 => f i++gather f (i+1) n

def locate (P : Word) (n m k i : Nat) := axis (atLane P n m i) k
def lowX (P : Word) (x : Row) (n m k i : Nat) :=
  Pass.readX (frame x (14*k)) (locate P n m k i)
def lowY (P : Word) (x : Row) (n m k i : Nat) :=
  Pass.readY (frame x (14*k+7)) (locate P n m k i-14)
def highY (P : Word) (x : Row) (n m i : Nat) :=
  Burst.Ytape (frame x (14*n)) (locate P n m n i) P.length
def highZ (P : Word) (x : Row) (n m i : Nat) :=
  Burst.Ztape (frame x (14*n)) (locate P n m n i) P.length

variable {P w : Word} {D : Plan} {x : Row} {n i k : Nat}

theorem retainedGather {f : Nat → Word} {g : Bool → Word}
    (e : ∀r b,w[r]?=some b → f (i+r)=Pass.printed g (select (i+r) k b)) :
    gather f i w.length=(retained k i w).flatMap g := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    have t := e 0 a rfl
    have l := ih (i:=i+1) (fun r b p => by
      rw [show i+1+r=i+(r+1) by omega]
      exact e (r+1) b p)
    rw [Nat.add_zero] at t
    rw [List.length_cons,gather,t,l,Pass.readRec]

theorem selectedGather {f : Nat → Word} {g : Bool → Word}
    (e : ∀r b,w[r]?=some b →
      f (i+r)=Pass.printed g (Burst.accept (select (i+r) k b) (Burst.odd (i+r) k))) :
    gather f i w.length=(Burst.took k i w).flatMap g := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    have t := e 0 a rfl
    have l := ih (i:=i+1) (fun r b p => by
      rw [show i+1+r=i+(r+1) by omega]
      exact e (r+1) b p)
    rw [Nat.add_zero] at t
    rw [List.length_cons,gather,t,l,Burst.took,List.flatMap_append]
    by_cases d : 2^k∣i <;> cases u : Burst.odd i k <;> simp [d,u,Burst.accept,Pass.printed,select]

theorem Bank.bytes (h : Bank x P n D w) (l : k≤n) :
    gather (lowX P x n D.width k) 0 w.length=(retained k 0 w).flatMap input := by
  apply retainedGather
  intro r b g
  rw [Nat.zero_add]
  exact ((h.get g).original.run l).1.read

theorem Bank.records (h : Bank x P n D w) (l : k<n) :
    gather (lowY P x n D.width k) 0 w.length=(retained k 0 w).flatMap output := by
  apply retainedGather
  intro r b g
  rw [Nat.zero_add]
  exact ((h.get g).original.lowY l).read

theorem Bank.write (h : Bank x P n D w) :
    gather (highY P x n D.width) 0 w.length=(retained n 0 w).flatMap (Burst.capture P) := by
  apply retainedGather
  intro r b g
  rw [Nat.zero_add]
  exact (h.get g).original.high.1

theorem Bank.read (h : Bank x P n D w) :
    gather (highZ P x n D.width) 0 w.length=(Burst.took n 0 w).flatMap (Burst.result P) := by
  apply selectedGather
  intro r b g
  rw [Nat.zero_add]
  exact (h.get g).original.high.2

def phaseX (P : Word) (x : Row) (n m k i : Nat) :=
  !frame x (14*k) (locate P n m k i+7)
def phaseY (P : Word) (x : Row) (n m k i : Nat) :=
  !frame x (14*k+7) (locate P n m k i-14+9)
def phaseZ (P : Word) (x : Row) (n m i : Nat) :=
  !frame x (14*n+17) (locate P n m n (i+Burst.padding n)-27+7)

theorem Bank.xPhase (h : Bank x P n D w) (l : k≤n) :
    phaseX P x n D.width k w.length=Burst.phaseX P (Burst.row P n w) n k w.length := by
  have e := ((h.spare (Nat.zero_le _)).original.run l).1 7 (by decide)
  have a := ((Burst.firstLane P n w).run l).1 7 (by decide)
  exact congrArg Bool.not (e.trans a.symm)

theorem Bank.yPhase (h : Bank x P n D w) (l : k≤n) :
    phaseY P x n D.width k w.length=Burst.phaseY P (Burst.row P n w) n k w.length := by
  by_cases q : k<n
  · have e := ((h.spare (Nat.zero_le _)).original.lowY q) 9 (by decide)
    have a := ((Burst.firstLane P n w).lowY q) 9 (by decide)
    exact congrArg Bool.not (e.trans a.symm)
  have e := (h.spare (Nat.zero_le _)).original.start
  have a := (Burst.firstLane P n w).start
  rw [Burst.program] at e a
  have r := (Burst.runPart (c:=none) e.1 e.2).1 9 (by decide)
  have s := (Burst.runPart (c:=none) a.1 a.2).1 9 (by decide)
  rw [←Ruler.add] at r s
  rw [show k=n by omega]
  exact congrArg Bool.not (r.trans s.symm)

theorem Bank.zPhase (h : Bank x P n D w) :
    phaseZ P x n D.width w.length=Burst.phaseZ P (Burst.row P n w) n w.length := by
  have e := (h.spare (Nat.le_refl _)).original.start
  have a := ((Burst.mounted P n w).2.1 _ (Nat.le_refl _)).start
  rw [Burst.program] at e a
  have r := (Burst.runPart (c:=none) e.1 e.2).2.1 7 (by decide)
  have s := (Burst.runPart (c:=none) a.1 a.2).2.1 7 (by decide)
  rw [←Ruler.add] at r s
  exact congrArg Bool.not (r.trans s.symm)

end Rule30.TrackSpool.Spindle.Reel
