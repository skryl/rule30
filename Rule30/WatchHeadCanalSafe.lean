import Rule30.WatchHeadCanalPacket

/-! A closed set of eleven-bit prefixes makes the current station
and every copy farther west permanently silent. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed

def safe : Nat → List Nat
  | 0 => [36,60,92,164,220,316,348,420,448,476,572,604,612,676,704,732,828,860,988,1084,1116,1124,1188,1244,1260,1340,1372,1472,1500,1532,1596,1628,1636,1700,1728,1756,1852,1884,1956,2012]
  | 1 => [70,126,190,198,326,446,454,582,608,702,838,958,966,1030,1094,1120,1150,1222,1350,1470,1478,1606,1632,1726,1734,1830,1862,1982,1990]
  | 2 => [106,130,234,362,386,506,618,642,874,945,1002,1130,1154,1258,1386,1410,1546,1642,1666,1713,1770,1898,1969,2026]
  | 3 => [42,154,170,298,454,522,554,666,710,794,810,938,1066,1178,1194,1222,1322,1478,1546,1706,1734,1834,1962,1990]
  | 4 => [107,171,427,491,619,683,747,795,875,1003,1131,1195,1451,1515,1643,1771,1819,1899,1963,2027]
  | 5 => [40,168,296,424,552,680,936,1064,1192,1320,1448,1576,1704,1960]
  | 6 => [108,172,428,684,876,1004,1132,1196,1452,1516,1644,1708,1900,1964,2028]
  | 7 => [39,167,295,423,679,935,1063,1191,1319,1447,1703,1959]
  | 8 => [120,184,440,696,1016,1144,1208,1464,1528,1656,1720,1976,2040]
  | 9 => [13,141,397,653,909,1037,1165,1421,1677,1933]
  | 10 => [20,212,468,724,1044,1236,1492,1556,1748,2004]
  | 11 => [54,86,342,598,822,1078,1110,1366,1590,1622,1878]
  | 12 => [83,211,339,467,851,979,1107,1235,1363,1491,1619,1747,1875,2003]
  | _ => []

private def next (t z : Nat) (a : Bool) :=
  evolve (join 1 1 (clock t).toNat (join 1 11 z a.toNat)) 1%2^11

private theorem table : ∀ p : Fin 13, ∀ z∈safe p.val,
    (clock p.val=false → z.testBit 0=false) ∧
    ∀ a : Bool, next p.val z a∈safe ((p.val+1)%13) := by decide +kernel

def Locked (x : Row) (b : Int) (t : Nat) :=
  Lower x b t ∧ ∃ z∈safe (t%13), Has x (b+1) 11 z

def Off (x : Row) (b : Int) :=
  ∀ i t : Nat, ¬hit (run x t) (b-41*↑i)

private theorem literal (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i hi
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

variable {x : Row} {b : Int} {t k : Nat}

theorem Locked.step (h : Locked x b t) : ¬hit x b ∧ Locked (Rule30.step x) b (t+1) := by
  obtain ⟨l,z,hz,u⟩ := h
  obtain ⟨a,f⟩ := table ⟨t%13,by omega⟩ _ hz
  have r : clock (t%13)=clock t := by simp [clock]
  rw [r] at a
  have d : ¬hit x b := by
    rintro ⟨e,g⟩
    rw [l.current] at e
    have v := u 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero,a e,g] at v
    contradiction
  refine ⟨d,l.next d,next t z (x (b+1+↑(11:Nat))),?_,?_⟩
  · specialize f (x (b+1+↑(11:Nat)))
    simp only [next,r,show (t%13+1)%13=(t+1)%13 by omega] at f
    exact f
  have m := literal x b
  rw [l.current] at m
  have v := (m.append (u.append (literal x _))).after (m:=11) 1 (by decide)
  intro i hi
  rw [next,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact v _ hi

theorem Locked.forever (h : Locked x b t) : Off x b := by
  intro i j
  have a : Locked (run x j) b (t+j) := by
    induction j with
    | zero => exact h
    | succ j ih => exact ih.step.2
  cases i with
  | zero => simpa using a.step.1
  | succ i => exact a.1.far i

theorem trace.off (h : trace x b t k) (g : Off (run x k) b) : Off x b := by
  intro i j
  by_cases l : j<k
  · exact h.dark i _ l
  rw [show j=k+(j-k) by omega,run_add]
  exact g i (j-k)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
