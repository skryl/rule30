import Rule30.BobbinRelayRailRecountOrigin

/-!
A single tick-one write determines every later return of the counter
loop. Inverting just that write inverts every later sampled positivity
flag, no matter how many additions, withdrawals or feedback instructions
intervene. The sites and dates are externally scheduled.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Recount.Cycle
open RingScan
set_option Elab.async false

def offset (m : Nat) (v : Bool) := if v then 0 else period m

theorem shifted (m : Nat) (v : Bool) (j : Nat) :
    script m (offset m v+j)=script m j := by cases v <;> simp [script,offset]

theorem launch (m : Nat) (v : Bool) :
    value (script m) (offset m v)=Counter.count v := by
  cases v with
  | true => rfl
  | false =>
    have a := alternates m 1
    rw [start,Nat.mul_one] at a
    exact a

theorem runCounter (m : Nat) (y v : Bool) (j : Nat) :
    Ready (passes (changed m y v) (depth (script m) 0 j))
      (27+width (script m) 0 j) (value (script m) (offset m v+j)) (Recount.feed (script m) j) := by
  induction j with
  | zero => rw [Nat.add_zero,launch];exact boot m y v
  | succ j ih =>
    have a := all m (offset m v+j+1) _ (Nat.lt_succ_self (offset m v+j))
    rw [shifted] at a
    rw [Recount.expose] at ih
    unfold Recount.depth Recount.width
    rw [Recount.last,Recount.last _ Pipe.width,Nat.zero_add,passes_add,
      ←Nat.add_assoc 27,←Nat.add_assoc (offset m v),value,shifted]
    exact Op.run _ ih a

theorem state (m : Nat) (v : Bool) (k : Nat) :
    positive (value (script m) (offset m v+gate m k))=(bit k ^^ !v) := by
  cases v with
  | true =>
    rw [offset,if_pos rfl,Nat.zero_add,returned,alternates]
    cases bit k <;> rfl
  | false =>
    have a : offset m false+gate m k=gate m (k+1) := by
      change period m+gate m k=gate m (k+1)
      rw [gate,gate,start,start,Nat.mul_succ];omega
    rw [a,returned,alternates,bit]
    cases bit k <;> rfl

def delay (m k : Nat) := time (script m) (gate m k) 0
def site (m k : Nat) : Int :=
  ↑(1+delay m k : Nat)-↑(27+width (script m) 0 (gate m k)+4 : Nat)

theorem forcedEvery (m : Nat) (y v : Bool) (k : Nat) :
    run (trial m y v) (delay m k) (site m k)=(bit k ^^ !v) := by
  have a := runCounter m y v (gate m k)
  rw [Recount.expose,last] at a
  have t := (controls (b:=false) (s:=Recount.feed (script m) (gate m k+1)) a).1
  rw [←passes_add,state] at t
  exact (observeAt _ _ _ _ _ _ (by unfold bound;omega)
    (by unfold bound cut;omega)).trans t

theorem untouched (m : Nat) (y : Bool) (k : Nat) :
    run (source m y) (1+delay m k) (site m k)=(bit k ^^ !y) := by
  rw [run_add,←unedited,forcedEvery]

theorem flipsAll (m : Nat) (y : Bool) (k : Nat) :
    run (trial m y (!y)) (delay m k) (site m k)≠
      run (source m y) (1+delay m k) (site m k) := by
  rw [forcedEvery,untouched]
  cases bit k <;> cases y <;> decide

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Recount.Cycle
