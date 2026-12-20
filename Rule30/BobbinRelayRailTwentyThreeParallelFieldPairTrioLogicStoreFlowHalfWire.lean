import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowHalfRot
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowAlignedRaw

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The 143 inverse ticks leave a one-tick phase shift at the next control. Split the arithmetic at short horizontal records.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

namespace Half.Wiring
open Field.Crystal

def head (s : Tape) := Rec.concat Half.block.testBit 82 s
def post (s : Tape) := assemble clean (Project.select Prod.snd (stage s))
def prior := preamble.reverse ++ walk (stack 5) (head empty) 82
def phase := (stack 12).take 143
def shoulder (s : Tape) := assemble Aligned.route
  (Aligned.preimage head 82 (stack 5) (Aligned.preimage post 1366 prior s))

theorem shoulderSize : Prefix shoulder 1544 := by
  have p : Prefix stage 958 := (append prepare).thenDo (append bury)
  have q : Prefix post 1366 := (append clean).thenDo ((Project.prefixSize Prod.snd).thenDo p)
  have r : Prefix head 82 := fixed Half.block.testBit 82
  exact (append Aligned.route).thenDo
    ((Aligned.fixedInverse r (stack 5)).thenDo (Aligned.fixedInverse q prior))

theorem phaseSplit : stack 12=phase++[hot] := by rfl

theorem splitWalk (p : Prefix w n) (u : Trace) (s : Tape) (m : Nat) :
    walk u (w s) (n+m)=walk (walk u (w empty) n) s m := by
  induction m with
  | zero => exact Profile.cover (p.same _ _) _
  | succ m ih =>
    rw [Nat.add_succ,walk,ih,walk,show w s (n+m)=s m from congrFun (p.endAt _) _]

def afterClean :=
  digits "02120122120121212122021222120021220212121212121222021212120200012200001212020212012121212122121220000121212200212201220200212201220200212201220" |>.reverse
def afterProject :=
  digits "20122212122000000212212002122012200212212002020012120122012121212201220200212201220200212201220200212201220200212201220200212201220200212201220" |>.reverse

theorem one : walk prior (assemble clean empty) 154=afterClean := by decide +kernel
theorem two : walk afterClean (Project.select Prod.snd empty) 254=afterProject := by decide +kernel
theorem three : walk afterProject (assemble (List.replicate 20 .a) empty) 280=phase := by
  decide +kernel
theorem again : walk phase (assemble (List.replicate 20 .a) empty) 280=phase := by
  decide +kernel
theorem last : walk phase (assemble bury empty) 118=phase := by decide +kernel

theorem restored : walk prior (post empty) 1366=phase := by
  let many := List.replicate 20 Tile.a
  have p : Prefix (assemble clean) 154 := append clean
  have q : Prefix (assemble many) 280 := append many
  change walk prior (assemble clean (Project.select Prod.snd (assemble many (assemble many
    (assemble many (assemble bury empty)))))) (154+(254+(280+(280+(280+118)))))=_
  rw [splitWalk p,one,splitWalk (Project.prefixSize Prod.snd),two,
    splitWalk q,three,splitWalk q,again,splitWalk q,again,last]

end Half.Wiring

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
