import Rule30.CompassBellApertureSevenSoundPortRivetRun

/-! Each comparison remains sensitive eleven ticks before the
verdict. Changing only site 5 reverses the eastern pin at the
contact. All preceding receiver samples through tick 24 agree.
The intervention is a separate orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet

def shifted : Bool → Nat → List Nat
  | true,14 => [186,442,698,1210,1466,1722,1978]
  | true,15 => [139,395,651,1163,1419,1675,1931]
  | true,16 => [216,472,728,1240,1496,1752,2008]
  | true,17 => [76,332,588,1100,1356,1612,1868]
  | true,18 => [247,375,887,1015,1271,1399,1783,1911,2039]
  | true,19 => [16,272,528,784,1040,1296,1808]
  | true,20 => [56,440,824,952,1080,1464,1592,1848,1976]
  | true,21 => [76,140,460,652,844,1100,1164,1484,1612,1676]
  | true,22 => [247,375,471,631,727,1015,1143,1271,1399,1495,1655,1751,1783,2007]
  | true,23 => [16,80,272,528,592,784,912,1040,1104,1296,1616,1680,1808,1936]
  | true,24 => [56,216,248,440,760,824,952,984,1080,1240,1272,1464,1592,1752,1848,1976,2008]
  | false,14 => [86,214,342,598,854,982,1110,1238,1366,1750,1878,2006]
  | false,15 => [82,210,338,594,850,978,1106,1234,1362,1746,1874,2002]
  | false,16 => [94,222,350,606,862,990,1118,1246,1374,1758,1886,2014]
  | false,17 => [67,195,323,579,835,963,1091,1219,1347,1731,1859,1987]
  | false,18 => [100,228,356,612,868,996,1124,1252,1380,1764,1892,2020]
  | false,19 => [62,190,318,574,830,958,1086,1214,1342,1726,1854,1982]
  | false,20 => [66,130,386,450,642,834,962,1090,1154,1410,1474,1602,1858,1922,1986]
  | false,21 => [102,198,230,358,454,614,710,998,1126,1222,1254,1382,1478,1638,1734,1766,1990]
  | false,22 => [58,106,186,314,362,570,618,826,954,1082,1130,1210,1338,1386,1642,1722,1850,1898,1978]
  | false,23 => [74,138,170,298,394,458,650,810,842,938,970,1098,1162,1194,1322,1418,1482,1610,1706,1834,1866,1930,1962,1994]
  | false,24 => [123,171,219,251,379,427,475,491,635,683,731,1003,1019,1147,1195,1243,1275,1403,1451,1499,1515,1659,1755,1787,1963,2011,2027]
  | _,i => safe (i%13)

def edit (x : Row) := Sentry.flip x 5

theorem one (x : Row) : edit x 5= !x 5 ∧ ∀i,i≠5 → edit x i=x i := by
  refine ⟨by simp [edit,Sentry.flip,Tower.trial],?_⟩
  intro i l
  rw [edit,Sentry.flip,Tower.trial,if_neg l]

set_option maxHeartbeats 1200000 in
private theorem chain : ∀(a : Bool) (i : Fin 10),
    Edge (shifted a (14+i.val)) (shifted a (14+i.val+1))
      (card a false (14+i.val)) := by decide +kernel

variable {p : Feed} {x : Row} {a : Bool} {t j : Nat}

private theorem start (h : Owns x (levels a 14)) :
    Owns (edit x) (shifted a 14) := by
  obtain ⟨z,g,e⟩ := h
  have tab : ∀b : Bool,∀v∈levels b 14,(v ^^^ 2^4)∈shifted b 14 := by decide +kernel
  refine ⟨z ^^^ 2^4,tab _ _ g,?_⟩
  intro i l
  rw [Nat.testBit_xor,Nat.testBit_two_pow,e _ l,edit,Sentry.flip,Tower.trial]
  by_cases d : i=4
  · subst i
    simp
  simp [show (1:Int)+↑i≠5 by omega,show 4≠i by omega]

theorem altered (h : Stage x p) (l : t≤10) :
    Aligned (run (edit (run x 14)) t) (wave p) (14+t) ∧
      Owns (run (edit (run x 14)) t) (shifted (p 0).1 (14+t)) := by
  obtain ⟨u,v⟩ := tested h (t:=14) (by decide)
  have m : Aligned (edit (run x 14)) (wave p) 14 := by
    intro i
    rw [(one _).2 _ (by omega),u]
  apply through _ _ m (start v)
  intro i lo hi
  rw [localCard _ (by omega),show card (p 0).1 (p 0).2 i=card (p 0).1 false i
    by simp [card,show i≠24 by omega]]
  have f := chain (p 0).1 ⟨i-14,by omega⟩
  simpa only [show 14+(i-14)=i by omega] using f

theorem sameWest (h : Stage x p) (l : t≤10) :
    ∀i≤0,run (edit (run x 14)) t i=run x (14+t) i := by
  intro i d
  obtain ⟨n,rfl⟩ : ∃n:Nat,i= -↑n := ⟨(-i).toNat,by omega⟩
  exact ((altered h l).1 n).trans ((tested h (by omega : 14+t≤24)).1 n).symm

theorem reverse (h : Stage x p) :
    let y := edit (run x 14)
    (∀t<11,Regular (run y t) (14+t)) ∧
    Pins (run y 10) (!(p 0).1) (p 0).2 ∧
    Verdict (run y 11) (!(p 0).1) (p 0).2 := by
  have k := altered h (t:=10) (by decide)
  obtain ⟨z,g,c⟩ := k.2
  have tab : ∀a : Bool, ∀z∈shifted a 24,z.testBit 0=(!a) := by decide +kernel
  have r : run (edit (run x 14)) 10 1=(!(p 0).1) :=
    (c 0 (by decide)).symm.trans (tab _ _ g)
  exact ⟨fun t l=>regular (altered h (by omega : t≤10)).1 (by omega),
    pins k.1 r,verdict k.1 r⟩

theorem changes (h : Stage x p) (l : Live p j) :
    let y := edit (run x (26*j+14))
    (∀t<11,∀i≤0,run y t i=run x (26*j+14+t) i) ∧
    (Sound.alarmBit.fires (run y 11) ↔ ¬Sound.alarmBit.fires (run x (date j))) := by
  rw [run_add]
  have m := stageAt h l
  refine ⟨?_,?_⟩
  · intro t g i b
    rw [Nat.add_assoc,run_add x (26*j) (14+t)]
    exact sameWest m (by omega) i b
  rw [(reverse m).2.2.alarm,(reading h l).2.alarm,rest,Nat.add_zero]
  cases (p j).1 <;> cases (p j).2 <;> decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
