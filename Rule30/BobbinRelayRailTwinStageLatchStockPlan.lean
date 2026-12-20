import Rule30.BobbinRelayRailTwinStageLatchStockFill

/-!
Encode a known request at visit j by a finite perturbation of the
uniform strip. The command before that visit leaves its whole suffix
in exactly the required phase. This is useful as a timer, even though
it is not a reusable branch on unknown data.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch.Stock
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def packet : Nat → Tape
  | 0 => Rec.concat special.testBit 2932 stock
  | j+1 => Rec.concat record 2932 (fillTrace period (packet j))

def script (j : Nat) (b : Bool) := if b then stock else packet j
def next (j : Nat) (b : Bool) := script (j-1) (b || (j==0))
def remnant := period.drop 26
def supply (j : Nat) (b : Bool) :=
  Rec.concat program 2932 (fillTrace remnant (next j b))

theorem unfoldScript (j : Nat) (b : Bool) :
    script j b=Rec.concat (plate (fire j b)) 2932 (fillTrace period (next j b)) := by
  cases b with
  | true =>
    change stock=Rec.concat record 2932 (fillTrace period stock)
    rw [full];exact copy
  | false =>
    cases j with
    | zero =>
      change Rec.concat special.testBit 2932 stock=
        Rec.concat special.testBit 2932 (fillTrace period stock)
      rw [full]
    | succ j => rfl

theorem localFar {x y : Tape} {l : Nat} (t : Trace) (e : ∀ i,l≤i → x i=y i)
    (i : Nat) (hi : l+2*t.length≤i) : fillTrace t x i=fillTrace t y i := by
  induction t generalizing i with
  | nil => exact e i hi
  | cons q t ih =>
    rw [List.length_cons] at hi
    have h := fillWindow (n:=l+2*t.length) (i:=i) (by omega) ih q
    have v := fillWindow (n:=l+2*t.length) (i:=i) (x:=fillTrace t y) (y:=fillTrace t y)
      (by omega) (fun _ _ => rfl) q
    exact h.trans v.symm

theorem exterior (j i : Nat) (h : 3622*j+31≤i) : packet j i=stock i := by
  induction j generalizing i with
  | zero =>
    apply Eq.trans _ (congrFun copy i).symm
    rw [packet,Rec.concat,Rec.concat]
    split
    · have z : (0x6254c736:Nat).testBit i=false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0x6254c736<2^31 by decide)
          (Nat.pow_le_pow_right (by decide) (show 31≤i by omega)))
      rw [special,Nat.testBit_xor,z,Bool.xor_false];rfl
    · rfl
  | succ j ih =>
    rw [packet,copy,Rec.concat,Rec.concat]
    split
    · rfl
    rw [localFar period ih _ (by rw [show period.length=345 by rfl];omega),full]

theorem finite (j : Nat) (b : Bool) (i : Nat) (hi : 3622*j+31≤i) :
    supply j b i=supply 0 true i := by
  cases b with
  | true => rfl
  | false =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [supply,supply,Rec.concat,Rec.concat]
      split
      · rfl
      exact localFar remnant (exterior j) _ (by rw [show remnant.length=319 by rfl];omega)

theorem periodic (i : Nat) (hi : 3570≤i) : supply 0 true (i+2932)=supply 0 true i := by
  change Rec.concat program 2932 (fillTrace remnant stock) _=
    Rec.concat program 2932 (fillTrace remnant stock) _
  rw [Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega)]
  have len : remnant.length=319 := rfl
  have e : ∀ k,638≤k → fillTrace remnant stock k=steps stock 319 k := by
    intro k hk
    rw [farFill _ _ _ (by omega),len]
  rw [e _ (by omega),e _ (by omega),show i+2932-2932=2932+(i-2932) by omega]
  rw [←len]
  have shift (k j : Nat) (hj : 2*k≤j) : steps stock k (2932+j)=steps stock k j := by
    induction k generalizing j with
    | zero =>
      change (drop stock 2932) j=stock j
      exact congrFun ((congrArg (fun s => drop s 2932) copy).trans (Rec.tail _ _ _)) j
    | succ k ih =>
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤j by omega)
      rw [Nat.add_comm 2 z,←Nat.add_assoc,steps,push,push,Nat.add_assoc,Nat.add_assoc,
        ih _ (by omega),ih _ (by omega),ih _ (by omega)]
  exact shift _ _ (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch.Stock
