import Rule30.BobbinRelayRailTwinQuartetCorner

/-!
An independent even permutation at each of the four possible input
pairs. After routing, either of two fixed words folds D onto C and
fixes the remaining labels. One also increments the pulse count on D.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Routing
open Corner (Index Size Does atPair image)
open Op (swap turn carry merge)
set_option Elab.async false
set_option maxHeartbeats 5100000
set_option maxRecDepth 4700

abbrev Selector := Bool → Bool → Corner.Index

def route (f : Selector) :=
  ((atPair (f false false) false false ++ atPair (f true false) true false) ++
    atPair (f false true) false true) ++ atPair (f true true) true true

theorem size (f : Selector) : Size (route f) 126048 94320 :=
  (((Corner.size _ _ _).append (Corner.size _ _ _)).append (Corner.size _ _ _)).append
    (Corner.size _ _ _)

theorem effect (f : Selector) (a b : Bool) (j : Label) :
    Does (route f) a b j (image (f a b) j) 0 := by
  have t := (((Corner.effect (f false false) false false a b j).append
    (Corner.effect (f true false) true false a b _)).append
    (Corner.effect (f false true) false true a b _)).append
    (Corner.effect (f true true) true true a b _)
  cases a <;> cases b <;> simpa [route] using t

def fold : Label → Label
  | .d => .c
  | j => j

def score (active : Bool) (j : Label) := if active ∧ j=.d then 1 else 0

def close : Bool → List Op
  | false => [turn,turn,swap,turn,turn,turn,merge,turn,turn,swap,turn,swap]
  | true => [carry,swap,turn,merge,carry,swap]

def spanOf (active : Bool) := if active then 1979 else 2304
def timeOf (active : Bool) := if active then 1470 else 1725

theorem closeSize (active : Bool) :
    Size [.ops (close active)] (spanOf active) (timeOf active) := by
  constructor
  · cases active <;> rfl
  · cases active <;> rfl
  simp only [Line.Aligned,List.mem_singleton,forall_eq]
  cases active <;> decide +kernel

theorem closeEffect (active a b : Bool) (j : Label) :
    Does [.ops (close active)] a b j (fold j) (score active j) := by
  change label (close active) j=fold j ∧ raise (close active) j+0=score active j
  cases active <;> cases j <;> decide +kernel

structure Device where
  word : Line.Word
  width : Nat
  time : Nat
  next : Bool → Bool → Label → Label
  inc : Bool → Bool → Label → Nat
  geometry : Size word width time
  action : ∀a b j, Does word a b j (next a b j) (inc a b j)

def Device.thenDo (u v : Device) : Device where
  word := u.word++v.word
  width := u.width+v.width
  time := u.time+v.time
  next a b j := v.next a b (u.next a b j)
  inc a b j := u.inc a b j+v.inc a b (u.next a b j)
  geometry := u.geometry.append v.geometry
  action a b j := (u.action a b j).append (v.action a b _)

def stage (active : Bool) (f : Selector) : Device where
  word := route f++[.ops (close active)]
  width := 126048+spanOf active
  time := 94320+timeOf active
  next a b j := fold (image (f a b) j)
  inc a b j := score active (image (f a b) j)
  geometry := (size f).append (closeSize active)
  action a b j := by
    have t := (effect f a b j).append (closeEffect active a b _)
    rw [Nat.zero_add] at t
    exact t

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Routing
