import Rule30.HiddenFollowLoopField

/-!
A fixed cycle on the period-17 relay. Each entry lists the tick
relative to the start of a passage and the moving ray relative to
its two-block base. Entry eleven is entry zero of the next passage.
-/
namespace Rule30.HiddenFollow.Loop
open HiddenTile HiddenTile.Relay
open Ruler (frame)

def point : Nat → Nat × Nat
  | 0 => (12,138)
  | 1 => (19,129)
  | 2 => (29,122)
  | 3 => (33,117)
  | 4 => (36,111)
  | 5 => (41,103)
  | 6 => (45,98)
  | 7 => (50,91)
  | 8 => (60,77)
  | 9 => (63,75)
  | 10 => (66,74)
  | _ => (80,60)

def phase (i : Nat) := (point i).1
def ray (i : Nat) := (point i).2

def slots : Nat → Nat × Nat × Bool × Bool
  | 0 => (3,1,false,true)
  | 1 => (3,6,false,false)
  | 2 => (6,4,false,false)
  | 3 => (3,4,false,true)
  | 4 => (6,1,true,false)
  | 5 => (6,4,false,false)
  | 6 => (1,6,true,false)
  | 7 => (3,7,false,true)
  | 8 => (3,1,false,true)
  | 9 => (2,3,false,false)
  | _ => (2,1,false,true)

def op (i : Nat) : Gate :=
  let (u,v,s,t) := slots i
  ⟨phase (i+1)-phase i,ray i-ray (i+1),u,v,s,t⟩

def address (b c : Bool) : Nat → Bool
  | 1 => !b
  | 2 => b
  | 6 => false
  | 8 => c
  | 9 => !c
  | _ => true

def data (b c : Bool) (i : Nat) :=
  (field b c (phase i) >>> ray (i+1))%2^(2*(op i).delay+1)

set_option maxHeartbeats 8000000 in
theorem adequate : ∀ b, ∀ i : Fin 11, Enough (Relay.table b (phase i.val)) := by
  decide +kernel

theorem timing : ∀ i : Fin 11,
    let k := i.val
    phase k≤68 ∧ phase k+(op k).delay=phase (k+1) ∧
    ray (k+1)+(op k).address=ray k ∧ 0<(op k).delay := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem gates : ∀ b c, ∀ i : Fin 11,
    let k := i.val
    ray (k+1)+(2*(op k).delay+1)≤78+(Relay.table b (phase k)).bits ∧
    (data b c k).testBit (op k).address=address b c k ∧
    (op k).Valid (data b c k) := by decide +kernel

end Rule30.HiddenFollow.Loop
