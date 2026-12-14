import Rule30.Crossing.EchoProgram

/-!
Eleven two-bit instructions implement any map of the four states.
The compiler uses a single state-independent program for each map.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
open Packet Plan.Packed Routing Strip
open Switch (Pair)
open Path (State)

private def digit (n : Nat) : Instr :=
  match n%5 with
  | 1 => .lower
  | 2 => .swap
  | 3 => .upper
  | 4 => .merge
  | _ => .stay

private def unpack (n : Nat) : Nat → List Instr
  | 0 => []
  | k+1 => digit n :: unpack (n/5) k

private def programs : List (List Nat) := [
  [740434,37309,6059,1184,186548,2883309,434,59,
   30298,2173,617684,9,5923,298,48,6477059],
  [932742,14416547,2172,297,23254611,14429336,51486,4611,
   10863,257441,5193457,0,1488,23066,3,1040332],
  [151492,10867,3088422,47,54317,1287207,1038691,2,
   3723361,207736,3101211,986,238,13,4941,259082],
  [29617,1492,242,3723691,7442,115332,17,208066,
   1192,67,24707,51816,744736,41611,10361,32398086],
  [4663711,23254613,10861,1486,4650922,2885867,10297,922,
   54316,51488,25967286,1,7441,4613,16,5201661],
  [930184,577173,2059,184,115434,349809,2934,559,
   10298,14673,227059,4,923,2798,23,1398934],
  [271582,257442,5193461,7,51492,73367,1135297,22,
   1038711,1770236,1148086,361,38,113,1816,55957],
  [37207,23067,82,1040336,4617,13992,117,1770566,
   192,567,9082,11191,208086,354111,2236,7007461],
  [757461,54336,3723363,236,271586,6436036,207738,11,
   744672,41547,620242,197,1191,66,988,1295411],
  [1357911,1287211,1038692,36,257461,366836,1770238,111,
   207742,354047,229617,72,191,566,363,279786],
  [148934,8309,124048,39,41548,70809,45923,14,
   24809,9184,1131059,1809,198,73,9048,279789],
  [5957,332,4942,259086,957,2832,1817,55961,
   992,367,45242,1398947,51836,11211,1135361,1398086],
  [148086,7461,1211,744738,37211,576661,86,41613,
   5961,336,123536,10363,148947,8322,2072,6479617],
  [186036,115336,411,208067,23086,69961,586,354113,
   961,2836,45411,2238,41617,70822,447,1401492],
  [29786,1661,24711,51817,4786,14161,9086,11192,
   4961,1836,226211,1135363,10367,2242,227072,279617],
  [29789,1664,414,1295923,8323,14164,89,280298,
   2073,448,45414,55923,259184,56059,11184,6990434]]

private def index (s : Pair) := 2*s.1.toNat+s.2.toNat

private def lookup (a b c d : Pair) :=
  unpack (((programs[4*index a + index b]?).getD [])[4*index c + index d]?.getD 0) 11

abbrev Map := Pair → Pair

def compile (f : Map) :=
  lookup (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true))

private def spec (a b c d : Pair) : Map
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

theorem compile_length (f : Map) : (compile f).length = 11 := by rfl

set_option maxHeartbeats 4000000 in
private theorem exhaustive : ∀ a b c d e f g h u v : Bool,
    execute (u,v) (lookup (a,b) (c,d) (e,f) (g,h)) = spec (a,b) (c,d) (e,f) (g,h) (u,v) := by
  intro a b
  cases a <;> cases b <;> decide +kernel

private theorem checked (a b c d s : Pair) :
    execute s (lookup a b c d) = spec a b c d s :=
  exhaustive a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2 s.1 s.2

theorem correct (f : Map) (s : Pair) : execute s (compile f) = f s := by
  rw [compile,checked]
  obtain ⟨c,b⟩ := s
  cases c <;> cases b <;> rfl

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
