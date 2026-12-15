import Rule30.WatchHeadCanalDuplexTape
import Rule30.WatchHeadCanalTideResult

/-! A fixed absolute moving ray for every tape within capacity.
The chosen stage u is a function of the neutral prefix and length.
Both placements of the active token have exactly the same wiring. -/
namespace Rule30.SparseTag.Tide.Duplex

open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state seed)
open Cable.Duplex (Inlet records)
set_option maxRecDepth 4500

def K (N : Nat) := Duel.budget N+N+2
def u (B : Nat) (xs : Bits) (n : Nat) := min (time xs n) (K B)
def count (B : Nat) (xs : Bits) (n : Nat) := K B-u B xs n
def ray (N : Nat) := Cable.Duplex.ray (K N)
def point (B : Nat) (xs : Bits) (n : Nat) := Cable.Duplex.point (K B) (u B xs n)

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool)

def tests (a c : Bits) := records (count B xs n) a c
def checks := tests B xs n xs xs

theorem fits (a c : Bits) : u B xs n+(tests B xs n a c).length=K B := by
  rw [tests,Cable.Duplex.length,count,Nat.add_sub_of_le (show u B xs n≤K B from Nat.min_le_right _ _)]

def device (e : Nat) (a c : Bits) : Inlet where
  K := K B
  t := u B xs n
  ps := tests B xs n a c
  fits := fits B xs n a c
  ref := basis xs.length n
  address := address xs.length n
  entry := e
  order := 28
  power := period

def prepare (e : Nat) := device B xs n e xs xs
def inlet := prepare B xs n (entry xs n b)
def clock := (inlet B xs n b).clock
def physical := (inlet B xs n b).physical
def sample := run (physical B xs n b) (time xs n)

theorem loaded : (clock B xs n b).Loaded program :=
  (inlet B xs n b).loaded (Focus.agedLoaded (seed program) (shift xs.length n) (Focus.literal program))

theorem selected : (clock B xs n b).tap (address xs.length n+1)=ray B :=
  (inlet B xs n b).selected

variable (a : size xs.length n≤B)
include a

theorem moment : u B xs n=time xs n := by
  have e := Nat.le_trans (bound xs n) (Beat.monotone a)
  unfold u K
  rw [Nat.min_eq_left (by omega)]

theorem plenty : B+2≤count B xs n := by
  have e := Nat.le_trans (bound xs n) (Beat.monotone a)
  unfold count
  rw [moment B xs n a]
  unfold K;omega

theorem location : (clock B xs n b).tap (address xs.length n+1)+↑(time xs n)=point B xs n := by
  rw [←moment B xs n a]
  exact (inlet B xs n b).location

theorem signal : (clock B xs n b).row (age xs n)
    ((clock B xs n b).tap (address xs.length n+1))=b :=
  ((inlet B xs n b).signal (u:=age xs n) (moment B xs n a)).trans (phase xs n b)

theorem contact : sample B xs n b (point B xs n)=b := by
  rw [sample,←moment B xs n a]
  exact ((inlet B xs n b).contact (u:=age xs n) (moment B xs n a)).trans (phase xs n b)

omit a in
theorem positiveRank :
    (clock B xs n true).E+age xs n=launch (address xs.length n) (Ratio.payload n) :=
  arrival xs n

omit a in
theorem hit (j : Nat) (w : Bits) :
    let q := clock B xs n true
    q.parse (q.row (age xs n)) j w=true ↔ j=address xs.length n ∧ w=Ratio.payload n :=
  (clock B xs n true).parsed (positiveRank B xs n) j w

omit a in
theorem miss (j : Nat) (c : Bool) (w : Bits) :
    let q := clock B xs n false
    q.parse (q.row (age xs n)) j (c::w)=false :=
  Strike.Bad.excludes (c:=clock B xs n false) (n:=age xs n) (noTape xs n) j c w

omit a in
theorem qualified :
    let q := clock B xs n b
    q.Mark program.size 3 (q.row (age xs n)) ↔ b=true := by
  cases b
  · constructor
    · rintro ⟨j,v,_,g⟩
      exact False.elim (Bool.false_ne_true ((miss B xs n j true v).symm.trans g))
    intro h;cases h
  apply iff_of_true _ rfl
  have g := (Focus.Path.reaches (p:=program) (path xs n).live).1
  exact ⟨address xs.length n,[false,false,false]++
    stream (Depth.arm ((3*Ratio.half n+1)/2) false++Depth.group ((Ratio.half n+1)/2)),
    congrArg Fin.val (g.symm.trans (marked xs n).1),
    (hit B xs n _ (Ratio.payload n)).mpr ⟨rfl,rfl⟩⟩

end Rule30.SparseTag.Tide.Duplex
