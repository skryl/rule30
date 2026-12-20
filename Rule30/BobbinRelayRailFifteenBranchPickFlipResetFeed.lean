import Rule30.BobbinRelayRailFifteenBranchPickFlipResetOrder
import Rule30.BobbinRelayRailFifteenGrowthDiverge

/-!
Infinite streams of mixed orders. At each finite distance the
compiler needs a finite prefix of the program. No input register
or profile is consulted. The two starts differ only at ray 23.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Reset
open RingScan Carry Shadow.Control Counter
open Machine (Store Table)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

abbrev Program := Nat → Order

theorem joinLocal {s t : Tape} {k : Nat} (h : ∀i<k,s i=t i) (w : Tape) (l : Nat) :
    ∀i<l+k,Rec.concat w l s i=Rec.concat w l t i := by
  intro i hi
  rw [Rec.concat,Rec.concat]
  split
  · rfl
  exact h _ (by omega)

theorem Order.locality (a : Order) {s t : Tape} {k : Nat} (h : ∀i<k,s i=t i) :
    ∀i<a.width+k,a.plate s i=a.plate t i := by
  cases a with
  | change u => exact joinLocal (fillLocalMany h (pulses 31)) _ 4585
  | test =>
    have y := joinLocal (fillLocal h cold) zeroWord.testBit 82
    have z := joinLocal (loadLocal y Dispatch.terminal) Dispatch.plate 16
    rw [Order.width,show 104+k=6+(16+(82+k)) by omega]
    exact joinLocal z adapter 6

theorem Order.far (a : Order) (s : Tape) (i : Nat) (l : 2*a.cost≤i) :
    a.plate s (a.width+i)=steps s a.cost i := by
  cases a with
  | change t =>
    rw [Order.plate,Order.width,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left]
    exact farFill (pulses 31) s i l
  | test =>
    change 8≤i at l
    have e (j : Nat) (hj : 2≤j) : bridge (fill cold s) (82+j)=steps s 1 j := by
      rw [bridge,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left]
      exact fillWindow (n:=0) hj (fun _ _ => rfl) _
    rw [Order.plate,Order.width,Order.cost,stock,lookup,Dispatch.input,Rec.concat,
      if_neg (by omega),Rec.concat,if_neg (by omega),show 104+i-6-16=82+i by omega,
      loadWindow _ _ _ (by omega)]
    exact shifted e 3 i l

def unroll (f : Program) (j : Nat) : Nat → Tape
  | 0 => fun _ => false
  | k+1 => (f j).plate (unroll f (j+1) k)

def feed (f : Program) (j : Nat) : Tape := fun i => unroll f j (i+1) i
def seed (b : Bool) (f : Program) := Short.Growth.Shift.input b (feed f 0)

theorem stable (f : Program) (j k m i : Nat) (l : i<k) (e : k≤m) :
    unroll f j k i=unroll f j m i := by
  induction k generalizing j m i with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      have u := (f j).span
      exact (f j).locality (k:=k) (fun r hr => ih _ _ r hr (by omega)) _ (by omega)

theorem expose (f : Program) (j : Nat) :
    feed f j=(f j).plate (feed f (j+1)) := by
  funext i
  change unroll f j (i+1) i=_
  have u := (f j).span
  exact (f j).locality (k:=i)
    (fun r hr => (stable f (j+1) (r+1) i r (by omega) hr).symm) i (by omega)

theorem equal {f g : Program} {j k : Nat} (h : ∀ i,f (j+i)=g (k+i)) :
    feed f j=feed g k := by
  have e (m : Nat) : unroll f j m=unroll g k m := by
    induction m generalizing j k with
    | zero => rfl
    | succ m ih =>
      rw [unroll,unroll,show f j=g k from h 0,
        ih (j:=j+1) (k:=k+1) (fun i => by rw [Nat.add_assoc,Nat.add_assoc,h])]
  funext i;exact congrFun (e (i+1)) i

theorem oneBit (b v : Bool) (f : Program) : replace (seed b f) 23 v=seed v f :=
  Short.Growth.Shift.single b v _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Reset
