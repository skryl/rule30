import Rule30.WatchHeadCanalSluiceVeto

/-! A one-cell intervention is decisive one tick before the launch
and at every position along the unbounded path to the release pin. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
open Compass.Pulse (Word)
open ForwardLoom.Scale (detector)
open ForwardLoom.Balance (neighbor)

variable (xs : Word) (c : Bool)

def previous := run (physical xs c) (time xs-1)
def early := ForwardLoom.Balance.changed (previous xs c) (mouth xs)
def cell (t : Nat) := mouth xs-↑t
def flying (t : Nat) := run (physical xs c) (time xs+t)
def interrupt (t : Nat) := flip (flying xs c t) (cell xs t)

theorem one (i : Int) : early xs c i≠previous xs c i ↔
    i=neighbor (previous xs c) (mouth xs) :=
  ForwardLoom.Balance.single _ _ _

theorem preceding : Rule30.step (previous xs c)=sample xs c := by
  rw [previous,←run,show (time xs-1).succ=time xs by have := chronological xs;omega]
  rfl

theorem earlier : detector.eventually (early xs c) ↔ c=false := by
  have a : ¬detector.fires (previous xs c) :=
    before xs.length (time xs) (y:=physical xs c) (Nat.le_of_lt (chronological xs).2)
      (waiting xs c) (by have := chronological xs;omega : time xs-1≤_)
  have h := protection xs
  have e : Rule30.step (previous xs c) (mouth xs-1)=false := by
    rw [preceding]
    exact (journey xs c 0 (Nat.zero_le _)).1 (mouth xs-1) (by omega) (by omega)
  have b := ForwardLoom.Balance.reversal _ _ e
  rw [preceding] at b
  rw [early,ForwardLoom.Balance.subsequent _ (ForwardLoom.Balance.dark _ (by omega) a),
    whole xs c b.2,b.1,contact,Bool.not_eq_true']

theorem pathSite (t : Nat) (h : t≤travel xs) :
    port xs.length (time xs+t)=cell xs t := by
  have b := arrives xs
  unfold port cell mouth
  omega

theorem coast (t : Nat) (h : t≤travel xs) :
    Fresh xs.length (flying xs c t) (time xs+t) := by
  intro i hi
  rw [pathSite xs t h] at hi
  unfold cell at hi
  have q := (ordinary (sample xs c) (mouth xs) (travel xs)).west
    (x:=run (idle xs.length) (time xs)) (waiting xs c) t h i hi
  rw [flying,run_add,run_add]
  exact q

theorem flight (t : Nat) (h : t≤travel xs) {x : Row}
    (e : ∀i<cell xs t,x i=flying xs c t i) :
    detector.eventually x ↔ x (cell xs t)=true := by
  have a := coast xs c t h
  have b : time xs+t≤(station xs.length).ticks := by have := arrives xs;omega
  have d : Fresh xs.length x (time xs+t) := by
    intro i hi
    exact (e i (by rwa [←pathSite xs t h])).trans (a i hi)
  rw [controlled _ _ b d,pathSite xs t h]

theorem oneInFlight (t : Nat) (i : Int) :
    interrupt xs c t i≠flying xs c t i ↔ i=cell xs t := by
  by_cases h : i=cell xs t <;> simp [interrupt,flip,trial,h]

theorem reversal (t : Nat) (h : t≤travel xs) :
    detector.eventually (interrupt xs c t) ↔ c=false := by
  have a : ∀i<cell xs t,interrupt xs c t i=flying xs c t i := by
    intro i l
    rw [interrupt,flip,trial,if_neg (by omega)]
  have v : flying xs c t (cell xs t)=c := (journey xs c t h).2
  rw [flight xs c t h a,interrupt,flip,trial,if_pos rfl,v,Bool.not_eq_true']

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
