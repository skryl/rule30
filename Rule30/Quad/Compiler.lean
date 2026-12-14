import Rule30.Quad.Program

/-!
The 4-cycle, 3-cycle and rank-three merge generate all four-state
transformations. Breadth-first representatives cost at most eight
packets. Shorter paths are completed with neutral B tiles.
-/
namespace Rule30.Quad
open Channel

abbrev Map := Q → Q

private def digit (n : Nat) : Op :=
  match n%4 with
  | 1 => .roll
  | 2 => .turn
  | 3 => .merge
  | _ => .pad

private def unpack (n : Nat) : Nat → List Op
  | 0 => []
  | k+1 => digit n :: unpack (n/4) k

private def programs : List (List Nat) := [
  [24183,1501,13789,9693,375,46809,1497,1753,3447,6053,14041,13785,2423,7077,9945,63193],
  [6045,2925,1493,605,11702,747,46,702,374,11,762,0,438,175,101,698],
  [6061,93,877,621,1513,186,47,89,3510,190,235,14,3446,10,3,250],
  [7085,109,861,3949,1769,1785,2,43,2486,613,58,15,15798,174,62,1003],
  [1511,2926,1494,606,731,2989,45,701,373,745,761,41,151,1782,102,697],
  [11705,2903,2981,7129,11613,7799,477,7517,729,119,7673,473,11225,1879,1957,7609],
  [377,182,103,37,725,1949,479,469,414,1918,2023,670,21,118,167,633],
  [441,2806,166,87,445,1965,29,475,25,489,505,629,350,1902,2518,2535],
  [1515,94,878,622,23,185,3049,90,219,189,941,13,155,9,233,249],
  [378,181,758,38,726,487,7670,470,413,1917,8093,669,22,117,502,634],
  [3513,12197,855,933,3033,30681,503,2009,3421,2013,3703,221,217,8101,55,3577],
  [3449,5,54,245,154,121,2025,39,213,125,925,223,982,158,894,999],
  [1771,110,862,3950,27,2809,1,2793,215,357,57,1001,987,173,61,4013],
  [442,111,165,694,446,491,30,7606,26,7,506,630,349,1901,2517,10141],
  [2489,6,53,246,153,122,31,2537,214,126,231,3574,981,157,893,3997],
  [15801,11173,4005,3927,2777,30425,2521,631,985,10149,14297,247,15709,2525,989,15991]]

private def number (a b c d : Q) :=
  ((programs[4*a.val+b.val]?).getD [])[4*c.val+d.val]?.getD 0

def compile (f : Map) := unpack (number (f 0) (f 1) (f 2) (f 3)) 8

private def atIndex (a b c d : Q) : Map
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

theorem length (f : Map) : (compile f).length = 8 := by rfl

set_option maxHeartbeats 4000000 in
private theorem checkedMap : ∀ a b c d s : Q,
    finish s (unpack (number a b c d) 8) = atIndex a b c d s := by decide +kernel

theorem correct (f : Map) (s : Q) : finish s (compile f) = f s := by
  rw [compile,checkedMap]
  match s with
  | 0 | 1 | 2 | 3 => rfl

private theorem equal_time (n k : Nat) (s t : Q) :
    beats s (unpack n k) = beats t (unpack n k) := by
  induction k generalizing n s t with
  | zero => rfl
  | succ k ih =>
    have e : units (digit n) s = units (digit n) t := by unfold digit;split <;> rfl
    rw [unpack,beats,beats,e,ih _ _ (act (digit n) t)]

theorem uniform (f : Map) (s : Q) : ticks s (compile f) = ticks 0 (compile f) :=
  congrArg (12*·) (equal_time _ _ s 0)

theorem compiled (f : Map) (s : Q) :
    Pass (tokens (compile f)) (reg s) (reg (f s)) (ticks 0 (compile f)) := by
  have h := pass s (compile f)
  rwa [correct,uniform] at h

end Rule30.Quad
