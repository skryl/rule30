import Rule30.CompassBellApertureSevenSoundPortRivetFlow

/-! Reachable eleven-site words. Validation includes both choices
of a fresh bit above site 11 on every tick. A match recovers the
same admissible set regardless of the remaining program. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet

def levels : Bool → Nat → List Nat
  | true,4 => [106,170,426,490,618,682,746,794,874,1002,1130,1194,1450,1514,1642,1770,1818,1898,1962,2026]
  | true,5 => [42,170,298,426,554,682,938,1066,1194,1322,1450,1578,1706,1962]
  | true,6 => [106,170,426,682,874,1002,1130,1194,1450,1514,1642,1706,1898,1962,2026]
  | true,7 => [42,170,298,426,682,938,1066,1194,1322,1450,1706,1962]
  | true,8 => [106,170,426,682,1002,1130,1194,1450,1514,1642,1706,1962,2026]
  | true,9 => [42,170,426,682,938,1066,1194,1450,1706,1962]
  | true,10 => [106,170,426,682,1130,1194,1450,1642,1706,1962]
  | true,11 => [170,426,682,938,1194,1450,1706,1962]
  | true,12 => [170,426,682,1194,1450,1706,1962]
  | true,13 => [170,426,682,1194,1450,1706,1962]
  | true,14 => [170,426,682,1194,1450,1706,1962]
  | true,15 => [171,427,683,1195,1451,1707,1963]
  | true,16 => [168,424,680,1192,1448,1704,1960]
  | true,17 => [172,428,684,1196,1452,1708,1964]
  | true,18 => [167,423,679,1191,1447,1703,1959]
  | true,19 => [184,440,696,1208,1464,1720,1976]
  | true,20 => [140,396,652,1164,1420,1676,1932]
  | true,21 => [214,470,726,1238,1494,1750,2006]
  | true,22 => [82,338,594,1106,1362,1618,1874]
  | true,23 => [222,350,862,990,1246,1374,1758,1886,2014]
  | true,24 => [67,323,579,835,1091,1347,1859]
  | true,25 => [229,357,869,997,1253,1381,1765,1893,2021]
  | false,13 => [92,220,348,604,860,988,1116,1244,1372,1628,1756,1884]
  | false,14 => [70,198,326,582,838,966,1094,1222,1350,1734,1862,1990]
  | false,15 => [106,234,362,618,874,1002,1130,1258,1386,1770,1898,2026]
  | false,16 => [42,170,298,554,810,938,1066,1194,1322,1706,1834,1962]
  | false,17 => [107,171,427,491,683,875,1003,1131,1195,1451,1515,1643,1899,1963,2027]
  | _,i => safe (i%13)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
theorem table : ∀(a : Bool) (i : Fin 26),
    Edge (levels a i.val) (levels a (i.val+1)) (card a a i.val) := by decide +kernel

variable {p : Feed} {t : Nat} {x : Row}

theorem tested (h : Stage x p) (l : t≤24) :
    Aligned (run x t) (wave p) t ∧ Owns (run x t) (levels (p 0).1 t) := by
  have a : Owns x (levels (p 0).1 0) := by cases e : (p 0).1 <;> exact h.2
  have b : ∀i, 0≤i → i<0+t →
      Edge (levels (p 0).1 i) (levels (p 0).1 (i+1)) (wave p i) := by
    intro i _ d
    rw [localCard _ (by omega),show card (p 0).1 (p 0).2 i=card (p 0).1 (p 0).1 i
      by simp [card,show i≠24 by omega]]
    exact table _ ⟨i,by omega⟩
  simpa only [Nat.zero_add] using through (levels (p 0).1) t h.1 a b

theorem forward (h : Stage x p) (g : (p 0).1=(p 0).2) :
    Stage (run x 26) (rest p 1) := by
  have a : Owns x (levels (p 0).1 0) := by cases e : (p 0).1 <;> exact h.2
  have b : ∀i, 0≤i → i<0+26 →
      Edge (levels (p 0).1 i) (levels (p 0).1 (i+1)) (wave p i) := by
    intro i _ d
    rw [localCard _ (by omega),←g]
    exact table _ ⟨i,by omega⟩
  obtain ⟨v,q⟩ := through (levels (p 0).1) 26 h.1 a b
  refine ⟨v.change (fun j=>by rw [Nat.zero_add,Nat.zero_add,resume]),?_⟩
  cases e : (p 0).1 <;> rw [e] at q <;> exact q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
