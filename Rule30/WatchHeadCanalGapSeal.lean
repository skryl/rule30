import Rule30.WatchHeadCanalGapTable

/-! Thirty ones followed by 0100010 close a 01 receiver against
every possible right half-line on the ordinary period-533 tail.
No blank buffer or programmed alternating exterior is required. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
open Watched.Control (Rail pairs shove)
open Packet Plan.Packed
open Compare (Clear)

def table : List Frame :=
  [(true,[42,106,170,234,298,362,426,490,554,618,682,746,810,874,938,1002,1066,1130,1194,1258,1322,1386,1450,1514,1578,1642,1706,1770,1834,1898,1962,2026]),
    (true,[42,106,170,298,426,490,554,682,810,874,938,1002,1066,1130,1194,1322,1450,1514,1578,1642,1706,1834,1898,1962,2026]),
    (true,[42,106,170,298,426,490,554,682,874,938,1002,1066,1130,1194,1322,1450,1514,1578,1642,1706,1898,1962,2026]),
    (false,[42,106,170,298,426,554,682,874,938,1002,1066,1130,1194,1322,1450,1514,1578,1642,1706,1898,1962,2026]),
    (true,[43,107,171,299,427,683,875,939,1003,1067,1131,1195,1323,1451,1515,1643,1707,1899,1963,2027]),
    (false,[40,104,168,296,424,680,936,1000,1064,1128,1192,1320,1448,1512,1640,1704,1960,2024]),
    (false,[44,108,172,428,684,940,1004,1068,1132,1196,1452,1516,1644,1708,1964,2028]),
    (false,[38,102,166,422,678,934,1062,1126,1190,1446,1638,1702,1958]),
    (true,[123,187,443,699,955,1147,1211,1467,1659,1723,1979]),
    (false,[136,392,648,904,1160,1416,1672,1928])]

set_option maxHeartbeats 4000000 in
theorem checked : checks table=true := by decide +kernel

def shut := List.replicate 27 true ++ table.map Prod.fst

theorem length : shut.length=37 := by decide

theorem shape : shut=List.replicate 30 true ++
    [false,true,false,false,false,true,false] := by decide

theorem admitsPrefix {x : Row} (p : Has x 1 6 42) : Holds x table := by
  let f (i : Nat) := x (7+↑i)
  have h : Has x (1+↑(6:Nat)) 5 (Plan.Packed.pack f 5) := by
    intro i e
    simp [Plan.Packed.pack_bit,e,f]
  have a : ∀ v : Fin 32, join 1 6 42 v.val ∈ states table := by decide +kernel
  exact ⟨_,a ⟨_,Plan.Packed.pack_lt f 5⟩,p.append h⟩

theorem secure {x : Row} (p : West x shut) :
    Clear x 37 ∧ Locked (run x 37) 0 0 := by
  obtain ⟨h,w,s⟩ := shield p
  obtain ⟨d,r⟩ := tail w (admitsPrefix s) checked
  rw [show 37=27+10 by decide,run_add]
  refine ⟨?_,r⟩
  intro k l
  by_cases e : k<27
  · exact h k e
  rw [show k=27+(k-27) by omega,run_add]
  exact d _ (show k-27<10 by omega)

theorem permanent {x : Row} (p : West x shut) : ¬Watched.alarm.eventually x := by
  rintro ⟨t,f⟩
  obtain ⟨a,b⟩ := secure p
  by_cases l : t<37
  · exact a t l f
  have v := b.forever 0 (t-37)
  rw [←run_add,show 37+(t-37)=t by omega,show (0:Int)-41*↑(0:Nat)=0 by omega] at v
  exact v ((atZero _).mp f)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
