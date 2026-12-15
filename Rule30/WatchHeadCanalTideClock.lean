import Rule30.WatchHeadCanalTideTime

/-! Retain the raw moving header and literal starting tape. Both
promises use the same time, address and clock alignment. Only
the initial launch rank sees the placement of the active D token. -/
namespace Rule30.SparseTag.Tide
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state seed)
open ForwardLoom.Scale (detector)

variable (xs : Bits) (n : Nat) (b : Bool)

def prepare (e : Nat) : Sluice.Inlet where
  m := height (size xs.length n)
  t := time xs n
  live := (window xs n).1
  fits := Nat.le_of_lt (window xs n).2
  ref := basis xs.length n
  address := address xs.length n
  entry := e
  order := 28
  power := period

def inlet := prepare xs n (entry xs n b)
def clock := (inlet xs n b).clock
def physical := (inlet xs n b).physical
def sample := run (physical xs n b) (time xs n)

theorem loaded : (clock xs n b).Loaded program :=
  (inlet xs n b).loaded (Focus.agedLoaded (seed program) (shift xs.length n) (Focus.literal program))

theorem waiting :
    Sluice.Fresh (height (size xs.length n)) (sample xs n b) (time xs n) :=
  (inlet xs n b).waiting

theorem location : (clock xs n b).tap (address xs.length n+1)+↑(time xs n)=mouth xs n :=
  (inlet xs n b).location

theorem signal : (clock xs n b).row (age xs n)
    ((clock xs n b).tap (address xs.length n+1))=b :=
  ((inlet xs n b).signal (u:=age xs n) rfl).trans (phase xs n b)

theorem contact : sample xs n b (mouth xs n)=b :=
  ((inlet xs n b).contact (u:=age xs n) rfl).trans (phase xs n b)

theorem positiveRank :
    (clock xs n true).E+age xs n=launch (address xs.length n) (Ratio.payload n) :=
  arrival xs n

theorem hit (j : Nat) (w : Bits) :
    let q := clock xs n true
    q.parse (q.row (age xs n)) j w=true ↔ j=address xs.length n ∧ w=Ratio.payload n :=
  (clock xs n true).parsed (positiveRank xs n) j w

theorem miss (j : Nat) (c : Bool) (w : Bits) :
    let q := clock xs n false
    q.parse (q.row (age xs n)) j (c::w)=false :=
  Strike.Bad.excludes (c:=clock xs n false) (n:=age xs n) (noTape xs n) j c w

theorem qualified :
    let q := clock xs n b
    q.Mark program.size 3 (q.row (age xs n)) ↔ b=true := by
  cases b
  · constructor
    · rintro ⟨j,v,_,g⟩
      exact False.elim (Bool.false_ne_true ((miss xs n j true v).symm.trans g))
    intro h;cases h
  apply iff_of_true _ rfl
  have g := (Focus.Path.reaches (p:=program) (path xs n).live).1
  exact ⟨address xs.length n,[false,false,false]++
    stream (Depth.arm ((3*Ratio.half n+1)/2) false++Depth.group ((Ratio.half n+1)/2)),
    congrArg Fin.val (g.symm.trans (marked xs n).1),
    (hit xs n _ (Ratio.payload n)).mpr ⟨rfl,rfl⟩⟩

def report (N : Nat) := Sluice.report (height N)

theorem history (u : Nat) :
    detector.fires (run (physical xs n b) u) ↔ u=report (size xs.length n) ∧ b=true := by
  have q := Sluice.exact _ _ (x:=physical xs n b)
    (Nat.le_of_lt (window xs n).2) (waiting xs n b) u
  change detector.fires _ ↔ u=report (size xs.length n) ∧ sample xs n b (mouth xs n)=true at q
  rwa [contact] at q

theorem result : detector.eventually (physical xs n b) ↔ b=true := by
  constructor
  · rintro ⟨u,f⟩
    exact ((history xs n b u).mp f).2
  exact fun h => ⟨_,(history xs n b _).mpr ⟨rfl,h⟩⟩

end Rule30.SparseTag.Tide
