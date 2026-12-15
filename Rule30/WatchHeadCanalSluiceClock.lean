import Rule30.WatchHeadCanalSluiceInlet
import Rule30.WatchHeadCanalSluiceWatch

/-! Positive inputs have exactly the generated tape. On negative
inputs the raw reader cannot parse any nonempty tape at any address.
Both cases use the same time, position and receiver for each prefix. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
open Compass.Pulse (Word)
open ForwardLoom.Scale (detector)
open Flare.Focus.Path (state)
open SparseTag.Strike (Bad)

variable (xs : Word) (c : Bool)

def inlet : Inlet where
  m := xs.length
  t := time xs
  live := (chronological xs).1
  fits := Nat.le_of_lt (chronological xs).2
  ref := basis xs
  address := address xs
  entry := entry xs c
  order := Flare.Focus.orderOf (Fast.raw program)
  power := Flare.Focus.power (Fast.raw program)

def clock := (inlet xs c).clock
def physical := (inlet xs c).physical
def sample := run (physical xs c) (time xs)

theorem loaded : (clock xs c).Loaded program :=
  (inlet xs c).loaded (Flare.Focus.agedLoaded origin (alignment xs) (Flare.Focus.literal program))

theorem waiting : Fresh xs.length (sample xs c) (time xs) := (inlet xs c).waiting

theorem location : (clock xs c).tap (address xs+1)+↑(time xs)=mouth xs :=
  (inlet xs c).location

theorem signal : (clock xs c).row (age xs) ((clock xs c).tap (address xs+1))=c :=
  ((inlet xs c).signal (u:=age xs) rfl).trans (phase xs c)

theorem contact : sample xs c (mouth xs)=c :=
  ((inlet xs c).contact (u:=age xs) rfl).trans (phase xs c)

theorem positiveRank : (clock xs true).E+age xs=launch (address xs) payload :=
  arrival xs

theorem negativeRank : Bad (12*xs.length+7) ((clock xs false).E+age xs) := by
  have d : 2^(12*xs.length+7+6) ∣ entry xs true+age xs := by
    rw [arrival,rank]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by unfold address index;omega :
      12*xs.length+7+6≤address xs)) (Queue.aligned _ _)
  apply SparseTag.Strike.bad d
  right
  change (entry xs true+age xs)%_=(entry xs false+age xs+2^(12*xs.length+7))%_
  rw [difference,gap,Nat.add_right_comm]

theorem hit (j : Nat) (w : Word) :
    let q := clock xs true
    q.parse (q.row (age xs)) j w=true ↔ j=address xs ∧ w=payload :=
  (clock xs true).parsed (positiveRank xs) j w

theorem miss (j : Nat) (b : Bool) (w : Word) :
    let q := clock xs false
    q.parse (q.row (age xs)) j (b::w)=false :=
  Bad.excludes (c:=clock xs false) (n:=age xs) (negativeRank xs) j b w

theorem qualified :
    let q := clock xs c
    q.Mark program.size 3 (q.row (age xs)) ↔ c=true := by
  cases c
  · constructor
    · rintro ⟨j,v,_,g⟩
      exact False.elim (Bool.false_ne_true ((miss xs j true v).symm.trans g))
    intro h;cases h
  apply iff_of_true _ rfl
  have g := (Flare.Focus.Path.reaches (active xs)).1
  exact ⟨address xs,[false,true],congrArg Fin.val (g.symm.trans (first xs).1.1),
    (hit xs _ payload).mpr ⟨rfl,rfl⟩⟩

theorem history (u : Nat) :
    detector.fires (run (physical xs c) u) ↔ u=report xs.length ∧ c=true := by
  have q := exact xs.length (time xs) (x:=physical xs c)
    (Nat.le_of_lt (chronological xs).2) (waiting xs c) u
  change detector.fires _ ↔ u=report xs.length ∧ sample xs c (mouth xs)=true at q
  rwa [contact] at q

theorem result : detector.eventually (physical xs c) ↔ marked xs c := by
  rw [decision]
  constructor
  · rintro ⟨u,f⟩
    exact ((history xs c u).mp f).2
  exact fun h => ⟨_,(history xs c _).mpr ⟨rfl,h⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
