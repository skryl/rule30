import Rule30.ForwardLoomBobbinStripeHeader

namespace Rule30.ForwardLoom.Bobbin.Stripe
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

/-! A row-only external reader, independent of the local alarm. -/
open Port (sample)

def age (x : Row) (n : Nat) := Binary.age 0 (tape x n)
def width (x : Row) (n k : Nat) (v : Word) :=
  k + (max ((age x n).log2+k*20) v.length+3)
def whenAt (x : Row) (n k : Nat) (v : Word) :=
  Binary.age k v+2^width x n k v*(age x n+1)-age x n

def Parse (x : Row) (n t k : Nat) (v : Word) :=
  ∃j : Int,j≤beginAt n ∧ sample x (2^width x n k v) j≠x j ∧
    ∀i,j<i → i≤beginAt n → sample x t i=sample x (whenAt x n k v) i

def table (x : Row) (n : Nat) : Word := List.ofFn fun i : Fin 21 => x (beginAt n+↑i.val)
def duration (x : Row) (n k : Nat) (b : Bool) (v : Word) :=
  Binary.pop k b+2^(k+1+v.length)*2*Binary.body
    (if b then Fast.fetchRaw Port.shape (table x n) (3*k) else [])
def Move (x : Row) (n t r : Nat) :=
  ∃k b v,Parse x n t k (b::v) ∧ r=duration (sample x t) n k b v
def Route (x : Row) (n : Nat) : Nat → Nat → Prop
  | 0,t => t=0
  | k+1,t => ∃s r,Route x n k s ∧ Move x n s r ∧ t=s+r
def Report (x : Row) (k t : Nat) :=
  ∃n,Header x n ∧ Route x n k t ∧ Parse x n t k []
def reader (x : Row) := ∃k t,Report x k t

theorem rank (w : Word) : age (board w) w.length=(sender w).E := by
  rw [age,read];rfl

theorem countAt (w : Word) (k : Nat) (v : Word) :
    width (board w) w.length k v=Binary.bits (sender w) 21 k v := by
  rw [width,rank];rfl

theorem timeAt (w : Word) (k : Nat) (v : Word) :
    whenAt (board w) w.length k v=
      (sender w).offset (Binary.age k v) (Binary.bits (sender w) 21 k v) := by
  rw [whenAt,countAt,rank];rfl

theorem parses (w : Word) (t k : Nat) (v : Word) :
    Parse (board w) w.length t k v ↔
      Binary.parse (sender w) 21 ((sender w).row t) k v=true := by
  rw [Parse,countAt,timeAt]
  exact Port.rawBand (sender w) t (Binary.age k v) (Binary.bits (sender w) 21 k v)

theorem moves (w : Word) (t r : Nat) :
    Move (board w) w.length t r ↔
      Binary.Move (sender w) (Fast.shape source) ((sender w).row t) r := by
  rw [Move,Binary.Move]
  apply exists_congr
  intro k
  apply exists_congr
  intro b
  apply exists_congr
  intro v
  exact and_congr (parses w t k (b::v)) Iff.rfl

theorem routes (w : Word) (k t : Nat) :
    Route (board w) w.length k t ↔ Port.Visit (sender w) k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [Route,Port.Visit]
    apply exists_congr
    intro s
    apply exists_congr
    intro r
    exact and_congr (ih s) (and_congr (moves w s r) Iff.rfl)

theorem reports (w : Word) (k t : Nat) : Report (board w) k t ↔ Port.Stop (sender w) k t := by
  rw [Report]
  constructor
  · rintro ⟨n,h,a,b⟩
    rw [(identified _ _).mp h] at a b
    exact ⟨(routes w _ _).mp a,(parses w _ _ _).mp b⟩
  rintro ⟨a,b⟩
  exact ⟨_,header w,(routes w _ _).mpr a,(parses w _ _ _).mpr b⟩

theorem firstTime (w : Word) (k t : Nat) :
    Report (board w) k t ↔ Port.FirstEmpty w k ∧ t=Binary.elapsed source w k := by
  rw [reports,stop]

theorem exactReader (w : Word) : reader (board w) ↔ Port.drains w := by
  rw [reader,←external w]
  exact exists_congr fun k => exists_congr fun t => reports w k t

theorem coupled {w : Word} (a : Domain w) : rings (board w) ↔ reader (board w) :=
  (exactAlarm a).trans (exactReader w).symm

end Rule30.ForwardLoom.Bobbin.Stripe
