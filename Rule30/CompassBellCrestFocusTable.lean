import Rule30.WatchHeadCanalCompareUnique

/-!
In the period-533 medium, the first two east sites cannot
temporarily depart from their quiet traces and rearm. Every
departure forces a local alarm within at most five further ticks.
The incoming suffix is arbitrary.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind

abbrev Cell := Bool × Bool × Bool × Bool × Bool
def bits (z : Nat) : Cell := (z.testBit 0,z.testBit 1,z.testBit 2,z.testBit 3,z.testBit 4)
def event (t : Nat) (z : Cell) := !clock t && z.1
def update (t : Nat) (z : Cell) (b : Bool) : Cell :=
  (localRule (clock t) z.1 z.2.1,localRule z.1 z.2.1 z.2.2.1,
    localRule z.2.1 z.2.2.1 z.2.2.2.1,localRule z.2.2.1 z.2.2.2.1 z.2.2.2.2,
    localRule z.2.2.2.1 z.2.2.2.2 b)

def reference : Nat → Nat
  | 0 => 4
  | 1 => 6
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | 5 => 0
  | 6 => 4
  | 7 => 7
  | 8 => 0
  | 9 => 5
  | 10 => 4
  | 11 => 6
  | 12 => 3
  | _ => 0

def expected (t : Nat) := reference t % 4

def table : Nat → List (Nat × Nat)
  | 0 => [(4,99),(20,11),(28,99)]
  | 1 => [(6,99),(14,99),(22,10),(30,99)]
  | 2 => [(2,99),(10,99),(18,9),(26,99)]
  | 3 => [(6,99),(10,99),(22,8),(26,99),(30,8)]
  | 4 => [(3,7),(11,99),(19,7),(27,99)]
  | 5 => [(4,6),(8,99),(20,6),(24,99),(28,6)]
  | 6 => [(6,5),(12,99),(14,5),(22,5),(28,99),(30,5)]
  | 7 => [(2,4),(7,99),(10,4),(18,4),(23,4),(26,4)]
  | 8 => [(6,3),(8,99),(10,3),(16,3),(22,3),(24,99),(26,3),(30,3)]
  | 9 => [(2,2),(10,2),(13,99),(18,2),(25,2),(26,2),(29,99)]
  | 10 => [(4,99),(6,1),(10,1),(14,1),(20,99),(22,1),(26,1),(30,1)]
  | 11 => [(3,0),(11,0),(14,99),(19,0),(22,99),(27,0),(30,99)]
  | 12 => [(3,99),(19,99)]
  | _ => []

def good (t : Nat) (v : Nat × Nat) :=
  (decide (t=11) || !(event t (bits v.1))) &&
  (decide (t=3) || decide (v.2≤11) || decide (v.1%8=reference t)) &&
  (decide (v.2≤5) || decide (v.1%4=expected t)) &&
  (decide (v.2≤4) || decide (v.1%2=expected t%2)) &&
  (event t (bits v.1) || [false,true].all (fun b =>
    (table ((t+1)%13)).any (fun w =>
      decide (bits w.1=update t (bits v.1) b) && (decide (v.2=99) || decide (w.2<v.2)))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
theorem checked : ∀ t : Fin 13,(table t.val).all (good t.val)=true := by decide +kernel

theorem agrees (n k : Nat) (e : n%4=k%4) :
    (bits n).1=(bits k).1 ∧ (bits n).2.1=(bits k).2.1 := by
  have g (i : Nat) (l : i<2) : n.testBit i=k.testBit i := by
    have q := congrArg (fun x => Nat.testBit x i) e
    change (n%2^2).testBit i=(k%2^2).testBit i at q
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] using q
  exact ⟨g 0 (by decide),g 1 (by decide)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind
