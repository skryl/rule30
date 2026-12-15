import Rule30.CompassBellCrestGridSeriesWindow

/-!
Unboundedly many local 01 alarms and full 16-bit packets can
move through unboundedly many stations on one silent trajectory.
This quantifies genuine extra pulses that the detector rejects.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
open Bell.Crest.Scan.Split.Grid.Series (Bank port setting suffixBit)

def Traffic (x : Row) (h i d : Nat) :=
  First x (position h i d) (instant d) ∧
    Packet.Has (run x (instant d)) (position h i d+1) 16 0xadb

theorem single (h i d : Nat) : Traffic (reference h i) h i d := by
  let k := port h i
  have p : k<k+2^h := by have := Nat.two_pow_pos h;omega
  have f := earliest .gt (k+2^h) k
  rw [show min (k+2^h) k=k by omega,which,if_neg (by omega),if_pos p] at f
  obtain ⟨u,_,q,_⟩ := contact f
  have z := lift u q
  change ∀ n : Nat,First (reference h i) (position h i n) (instant n) at z
  have y := ((depart p).arrival d).2.2
  rw [←run_add] at y
  exact ⟨z _,y⟩

theorem traffic {a : Bank} {i d : Nat} (on : a.mask[i]?=some true) (e : i≠a.n)
    (p : d≤2^a.h) : Traffic (layout a) a.h i d := by
  obtain ⟨g,r⟩ := single a.h i d
  constructor
  · refine ⟨?_,?_⟩
    · rw [hit,passage on e p _ (by omega) (by omega),passage on e p _ (by omega) (by omega)]
      exact g.1
    intro t l
    have y (x : Int) (b : position a.h i d≤x) (c : x≤position a.h i d+1) :
        run (layout a) t x=run (reference a.h i) t x := by
      apply light_cone
      intro j u v
      unfold instant at l
      unfold position at b c
      exact window on e _ (by unfold radius;omega) (by unfold radius;omega)
    rw [hit,y _ (by omega) (by omega),y _ (by omega) (by omega)]
    exact g.2 t l
  intro j l
  rw [passage on e p _ (by omega) (by omega)]
  exact r _ l

theorem separatedTraffic {h i j : Nat} (l : i<j) (d : Nat) :
    position h i d+16<position h j d := by
  have := Bell.Crest.Scan.Split.Grid.Series.spacing h l
  have := Nat.two_pow_pos h
  unfold position station origin;omega

theorem rejects (n : Nat) : ∃ a : Bank,
    ¬Watched.alarm.eventually (code.row a.seed) ∧
    ∀ i<n,∀ d≤n,Traffic (code.row a.seed) a.h (i+1) d := by
  let h := n+1
  let a := setting h 0 0 (Nat.zero_le _)
  have z : n<lastSlot h := by
    have t : h<2^h := Nat.lt_two_pow_self
    unfold lastSlot Bell.Crest.Scan.Split.Grid.Series.top
    unfold h at *;omega
  refine ⟨a,?_,?_⟩
  · rw [installed,verdict,Bank.hit]
    exact Nat.not_lt_zero _
  intro i l d u
  rw [installed]
  apply traffic
  · exact (suffixBit h 0 (i+1)).mpr ⟨Nat.zero_le _,by unfold lastSlot at z;omega⟩
  · change i+1≠0;omega
  change d≤2^h
  unfold lastSlot Bell.Crest.Scan.Split.Grid.Series.top at z;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
