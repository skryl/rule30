import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairRead

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
All 256 simultaneous updates fit exactly eight transitions. Each entry packs one word in base three, earliest generator in the units digit. The kernel checks every entry against the physical transition table.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

def digit (p : Bits) := 2*p.1.toNat+p.2.toNat
def pack (f : Table) :=
  digit (f (false,false)) + 4*digit (f (false,true)) +
  16*digit (f (true,false)) + 64*digit (f (true,true))

theorem bound (p : Bits) : digit p<4 := by
  obtain ⟨u,v⟩ := p
  cases u <;> cases v <;> decide

theorem below (f : Table) : pack f<256 := by
  have a := bound (f (false,false))
  have b := bound (f (false,true))
  have c := bound (f (true,false))
  have d := bound (f (true,true))
  unfold pack
  omega

theorem digitEqual (p q : Bits) (e : digit p=digit q) : p=q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction

theorem unique (f g : Table) (e : pack f=pack g) : f=g := by
  have a := bound (f (false,false))
  have b := bound (f (false,true))
  have c := bound (f (true,false))
  have d := bound (f (true,true))
  have j := bound (g (false,false))
  have k := bound (g (false,true))
  have l := bound (g (true,false))
  have m := bound (g (true,true))
  unfold pack at e
  funext p
  obtain ⟨u,v⟩ := p
  apply digitEqual
  cases u <;> cases v <;> omega

def enter : List Gate → Table
  | [],p => p
  | a::w,p => enter w (a.update p)

def unpack : Nat → Nat → List Gate
  | 0,_ => []
  | n+1,v => (if v%3=0 then Gate.turn else if v%3=1 then Gate.cycle else Gate.merge)::
      unpack n (v/3)

def words : Array Nat := #[
  3716, 808, 3182, 3992, 3715, 663, 2572, 388, 2257, 2527, 2365, 1114, 799, 4030, 1492, 3580,
  2375, 3866, 2273, 392, 532, 1158, 1153, 2962, 3046, 2569, 1176, 364, 103, 3810, 2439, 339,
  2573, 3045, 2408, 2255, 2371, 2971, 2352, 109, 1993, 2377, 3232, 2449, 3054, 84, 1111, 1513,
  1115, 2963, 3470, 950, 3694, 204, 2434, 855, 3459, 1081, 3417, 3487, 3451, 181, 1504, 1509,
  802, 535, 2368, 390, 3137, 3302, 554, 857, 571, 1021, 2391, 3001, 3081, 193, 336, 384,
  664, 2986, 259, 790, 752, 5417, 266, 4640, 2575, 4930, 5038, 5164, 3301, 5416, 1276, 5524,
  2526, 2290, 1137, 36, 2579, 5534, 302, 5231, 1162, 4909, 3345, 4764, 1057, 4567, 4945, 3363,
  3700, 2965, 757, 3298, 3692, 5651, 1343, 5648, 2296, 130, 1327, 1273, 856, 4504, 5230, 5647,
  3475, 3043, 1990, 3063, 2367, 136, 1165, 2944, 3461, 1019, 2456, 3530, 3460, 13, 2317, 3514,
  2571, 544, 2380, 2523, 2577, 559, 2722, 5527, 3044, 545, 3347, 4766, 28, 2758, 4477, 5550,
  2364, 3202, 2406, 3463, 2977, 2851, 2743, 5146, 3425, 2939, 3230, 2453, 3418, 61, 5173, 3337,
  1662, 3244, 2452, 3430, 1093, 4578, 3343, 868, 2316, 5171, 5489, 5324, 3529, 4555, 1261, 5878,
  3831, 100, 3468, 3448, 382, 3849, 741, 859, 3055, 3280, 3214, 1642, 1679, 86, 2315, 188,
  784, 165, 850, 184, 190, 4933, 262, 4636, 85, 4539, 4972, 4558, 858, 4919, 68, 4442,
  447, 2215, 2448, 1507, 3000, 2785, 4756, 5233, 2314, 3205, 2746, 1264, 776, 1283, 2732, 4562,
  1636, 385, 2248, 1528, 340, 4552, 4714, 5242, 1843, 4759, 1393, 5881, 1643, 5369, 6217, 5767]

def decoded (i : Nat) := unpack 8 words[i]!
def compile (f : Table) := decoded (pack f)

theorem length (f : Table) : (compile f).length=8 := by
  have e (k v : Nat) : (unpack k v).length=k := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih => rw [unpack,List.length_cons,ih]
  exact e _ _

theorem checked : ∀i : Fin 256,pack (enter (decoded i.val))=i.val := by
  decide +kernel

theorem correct (f : Table) : enter (compile f)=f :=
  unique _ _ (checked ⟨_,below f⟩)

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
