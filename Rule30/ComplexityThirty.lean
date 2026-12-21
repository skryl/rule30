import Rule30.ComplexityThirtyProgram
import Rule30.ComplexityThirtyRows40
import Rule30.ComplexityThirtyRows35

/-! A single Rule 30 run answers every finite layered thirty-state
branching program. This allows merging and a separate query at each
vertex. The initial cell values are allowed to depend on several inputs. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 2400
set_option exponentiation.threshold 65536

namespace Thirty
open Horizon

theorem checkedRows : Checks := by
  rintro ⟨k,hk⟩
  change verify k=true
  revert hk
  match k with
  | 0 => exact fun _ => row0
  | 1 => exact fun _ => row1
  | 2 => exact fun _ => row2
  | 3 => exact fun _ => row3
  | 4 => exact fun _ => row4
  | 5 => exact fun _ => row5
  | 6 => exact fun _ => row6
  | 7 => exact fun _ => row7
  | 8 => exact fun _ => row8
  | 9 => exact fun _ => row9
  | 10 => exact fun _ => row10
  | 11 => exact fun _ => row11
  | 12 => exact fun _ => row12
  | 13 => exact fun _ => row13
  | 14 => exact fun _ => row14
  | 15 => exact fun _ => row15
  | 16 => exact fun _ => row16
  | 17 => exact fun _ => row17
  | 18 => exact fun _ => row18
  | 19 => exact fun _ => row19
  | 20 => exact fun _ => row20
  | 21 => exact fun _ => row21
  | 22 => exact fun _ => row22
  | 23 => exact fun _ => row23
  | 24 => exact fun _ => row24
  | 25 => exact fun _ => row25
  | 26 => exact fun _ => row26
  | 27 => exact fun _ => row27
  | 28 => exact fun _ => row28
  | 29 => exact fun _ => row29
  | 30 => exact fun _ => row30
  | 31 => exact fun _ => row31
  | 32 => exact fun _ => row32
  | 33 => exact fun _ => row33
  | 34 => exact fun _ => row34
  | 35 => exact fun _ => row35
  | 36 => exact fun _ => row36
  | 37 => exact fun _ => row37
  | 38 => exact fun _ => row38
  | 39 => exact fun _ => row39
  | 40 => exact fun _ => row40
  | 41 => exact fun _ => row41
  | 42 => exact fun _ => row42
  | 43 => exact fun _ => row43
  | 44 => exact fun _ => row44
  | 45 => exact fun _ => row45
  | 46 => exact fun _ => row46
  | 47 => exact fun _ => row47
  | 48 => exact fun _ => row48
  | 49 => exact fun _ => row49
  | 50 => exact fun _ => row50
  | 51 => exact fun _ => row51
  | 52 => exact fun _ => row52
  | 53 => exact fun _ => row53
  | 54 => exact fun _ => row54
  | 55 => exact fun _ => row55
  | 56 => exact fun _ => row56
  | 57 => exact fun _ => row57
  | 58 => exact fun _ => row58
  | _+59 => omega

end Thirty
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

namespace Rule30.Complexity.Sweep.Drift
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Thirty
variable {α : Type}

theorem thirty (w : List (Layer α 30)) (v : α → Bool) :
    Rule30.run (sensor.window (thirtyCode.scan α) v (order w)) (207832320*w.length+13)
      (-95607480*(w.length:Int)-13) = decide ((evaluate v w 0).val=0) :=
  thirty_of checkedRows w v

end Rule30.Complexity.Sweep.Drift
