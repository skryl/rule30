import Rule30.QuickRelay

/-!
Two fixed layouts for a remote OR or NOT. The initial data v and u
are at sites 2 and 156. The program selects which of two operations
is performed between a send at site 55 and a receipt at site 35.
-/
namespace Rule30.Quick.Dispatch.Feed.Relay.Remote
open Return (Safe start half)

def op (mode u a : Bool) := if mode then !a else a||u

def panel (mode u v : Bool) :=
  seed v ||| ((if mode then 1874 else 0) <<< 112) ||| (u.toNat <<< 155)

def field (mode u v a : Bool) := set (half (panel mode u v) 168) 54 a
def settle (x : Nat) := sweep (Watched.tick false x) 4
def reply (x : Nat) (b : Bool) := settle (set (half x 107) 34 b)
def answer (mode u v a b : Bool) := reply (field mode u v a) b

def when (mode u v a b : Bool) : Nat :=
  if mode then
    if v then (if a then (if b then 533 else 437) else (if b then 717 else 469))
    else (if a then (if b then 533 else 613) else (if b then 541 else 421))
  else if u then
    if v then (if a then (if b then 485 else 445) else (if b then 477 else 573))
    else (if a then (if b then 717 else 645) else (if b then 485 else 685))
  else
    if v then (if a then (if b then 485 else 445) else (if b then 485 else 413))
    else (if a then (if b then 501 else 525) else (if b then 557 else 533))

def due (mode u v a : Bool) := when mode u v a (op mode u a)

theorem bounds : ∀ m u v a b : Bool, 413≤when m u v a b ∧ when m u v a b≤717 := by decide

def contains (x : Nat) (r : Bool) :=
  let y := half x 106
  let l := y.testBit 33
  y.testBit 35=l ∧ y.testBit 34=(l^^r) ∧ (r=true → l=false)

instance (x : Nat) (r : Bool) : Decidable (contains x r) := by
  unfold contains
  infer_instance

set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

theorem enter : ∀ m u v : Bool,
    Safe (panel m u v) ∧ test (panel m u v) (due m u v v) (op m u v)=true ∧
    (half (panel m u v) 168).testBit 54=v ∧
    alike (half (panel m u v) 144) (half (seed false) 144) 148 24=true := by decide +kernel

theorem relay : ∀ m u v a : Bool,
    Safe (field m u v a) ∧ test (field m u v a) (due m u v a-168) (op m u a)=true ∧
    (half (field m u v a) 107).testBit 34=op m u a ∧
    contains (field m u v a) (op m u a) ∧
    alike (field m u v a) (stage false false) 4 112=true := by decide +kernel

theorem check : ∀ m u v a b : Bool,
    Safe (answer m u v a b) ∧ test (answer m u v a b) (when m u v a b-280) b=true := by
  decide +kernel

end Rule30.Quick.Dispatch.Feed.Relay.Remote
