import Rule30.ForwardLoomToggleRelay

/-! The receiver sees the same two western zeros in all cases.
One mode restarts the westbound wave. The other mode and the
undisturbed background enter a common invariant. -/
namespace Rule30.ForwardLoom.Toggle
open Rotor.Front.Pair.Compass.Queue.Flare

private def powers (xs : List Nat) := xs.foldl (fun a i => a+2^i) 0

def capture : Nat → Nat
  | 0 => powers [14,142,398,530,654,910,1038,1166,1554,1678,1934,2062,
      2190,2446,2578,2702,2770,2958,3086,3214,3470,3602,3726,3982]
  | 1 => powers [19,211,467,723,831,1235,1555,1747,1855,2003,2067,2259,
      2515,2655,2771,2879,3091,3283,3539,3603,3795,3903,4051]
  | 2 => powers [60,92,348,448,604,828,1116,1472,1596,1628,1884,2108,
      2140,2396,2496,2652,2876,3008,3132,3420,3520,3676,3932]
  | 3 => powers [70,198,326,608,838,966,1120,1350,1478,1606,1734,1990,
      2118,2144,2246,2374,2502,2656,2886,3014,3142,3168,3270,3526,
      3680,3782,3910,4038]
  | 4 => powers [106,234,362,618,874,945,1002,1130,1386,1713,1770,1898,
      1969,2154,2282,2410,2666,2922,2993,3050,3178,3249,3306,3434,
      3690,3761,3946,4017]
  | 5 => powers [154,170,298,554,666,810,938,1066,1178,1322,1706,1834,
      1946,1962,2090,2202,2218,2346,2602,2714,2858,2986,3114,3226,
      3242,3370,3754,3882,4010]
  | 6 => powers [171,235,427,491,683,1003,1195,1515,1643,1771,1899,1963,
      2027,2219,2283,2475,2539,2731,2795,2923,3051,3179,3243,3499,
      3563,3691,3819,3947,4075]
  | 7 => powers [40,168,296,424,552,680,936,1064,1192,1704,1960,2088,
      2216,2344,2472,2600,2728,2984,3112,3368,3496,3624,3752,4008]
  | 8 => powers [108,172,428,684,876,1004,1196,1516,1644,1708,1900,1964,
      2156,2220,2476,2732,2924,3052,3180,3244,3500,3692,3756,3948,
      4012,4076]
  | 9 => powers [39,167,295,423,679,935,1063,1191,1319,1703,1959,2087,
      2215,2343,2471,2727,2983,3111,3239,3367,3495,3751,4007]
  | 10 => powers [121,185,441,697,1017,1209,1529,1657,1721,1977,2169,2233,
      2489,2745,3065,3193,3257,3513,3577,3705,3769,4025,4089]
  | _ => 0

def emerge : Nat → Nat
  | 0 => powers [786]
  | 1 => powers [447]
  | 2 => powers [128,640]
  | 3 => powers [448,704,960]
  | 4 => powers [97,609]
  | 5 => powers [178,690,946]
  | 6 => powers [159,415,671,927]
  | 7 => powers [224,480,736,992]
  | 8 => powers [48,304,560,816]
  | _ => 0

set_option maxHeartbeats 2000000 in
private theorem captureTable : ∀ j : Fin 11, check (120+39*↑j.val) false 12
    (capture j.val) (capture ((j.val+1)%11))=true := by decide +kernel

theorem sealedStep {t : Nat} (h : t<11) :
    Valid (120+39*↑t) false 12 (capture t) (capture ((t+1)%11)) :=
  proof (by decide) (captureTable ⟨t,h⟩)

set_option maxHeartbeats 2000000 in
private theorem emergeTable : ∀ j : Fin 8, check (120+39*↑j.val) false 10
    (emerge j.val) (emerge (j.val+1))=true := by decide +kernel

theorem openStep {t : Nat} (h : t<8) :
    Valid (120+39*↑t) false 10 (emerge t) (emerge (t+1)) :=
  proof (by decide) (emergeTable ⟨t,h⟩)

end Rule30.ForwardLoom.Toggle
