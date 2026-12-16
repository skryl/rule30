import Rule30.CompassQueueFlareDriftCrossFoldCode

/-! Literal storage of the regenerated pairs on one physical row per complete pass. All successive measurements use the same three offsets on the same moving record. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Fold
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}
open Rule30.CyclicScan

def base (k : Nat) (u v : Word) := site k u v-149
def stamp (k m i : Nat) := Echo.fresh (padding k m+m) (i*m)
def address (h : Int) (k m i : Nat) :=
  Echo.rayAt h (padding k m+m) (padding k m) i
def takePair (x : Row) (j : Int) := if x j then [x (j-2),x (j-1)] else []
def read (x : Row) (h : Int) (k m i : Nat) :=
  Echo.sample (fun z => takePair x (address h k m z+↑(stamp k m i))) 0 m

theorem getBank (k : Nat) (u v : Word) :
    Echo.Bank (run (row k u v)) (base k u v) (padding k u.length) (records u) := by
  rw [installed]
  exact (Hub.safe 0 (Hub.Parity.board v) false (bank k u)).ready

theorem selectPair {j : Int} (e : Echo.Copy x j a) : takePair x j=pairs a.toNat := by
  rw [takePair,e.1]
  cases a
  · rfl
  have z := e.2.2.2.2 rfl
  rw [z.2.1,z.2.2];rfl

theorem readAll (k i : Nat) (u v : Word) (l : i≤k) :
    let x := run (row k u v) (stamp k u.length i)
    read x (base k u v) k u.length i=pairs (weight u) := by
  dsimp only [read]
  have d : i*u.length≤padding k u.length := Nat.mul_le_mul_right _ l
  let f : CyclicScan.Pair → Word := fun p => pairs p.1.toNat
  have q : ∀ w,(records w).flatMap f=pairs (weight w) := by
    intro w
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [split,←pairsJoin,←ih]
      rfl
  rw [←q u]
  have g := getBank k u v
  conv => lhs;arg 3;rw [←sizes u]
  apply Echo.sample.read
  intro left p right e
  have r := g left p right e
  rw [sizes] at r
  exact selectPair (r.copy (stamp k u.length i)
    (by unfold stamp Echo.limit Echo.tap Echo.fresh;omega) (by unfold stamp Echo.fresh;omega))

theorem layerRead (k i : Nat) (u v : Word) :
    let j := k+i
    let x := row j u v
    let r := read (run x (stamp j u.length i)) (base j u v) j u.length i
    let t := (tape j (u++v)).length + later i k (weight (u++v))
    Scan.source (tape j (u++v)) t=Scan.low (blocks (width k) ++ r ++ pairs (weight v)) := by
  dsimp only
  rw [readAll _ _ _ _ (by omega),List.append_assoc,pairsJoin,weight,weight,weight,←List.count_append]
  exact (generation i k (u++v)).1

theorem ordered (l : 0<m) (i k : Nat) :
    stamp k m i<stamp k m (i+1) := by
  rw [stamp,stamp,Nat.succ_mul];unfold Echo.fresh;omega

theorem before (k : Nat) (u : Word) (l : 0<u.length) :
    stamp k u.length k<start k u := by
  rw [start,room,stamp]
  unfold Gate.stage Echo.fresh padding
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Fold
