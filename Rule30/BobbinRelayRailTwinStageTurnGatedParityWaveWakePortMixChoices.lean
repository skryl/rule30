import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixRelay

/-!
A pair of consecutive reference words and both physical arithmetic outcomes for each word.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def input (x : Row) (o : Int) (T n N r : Nat) (w : Tape) (b c : Bool) :=
  layout x o T n N r w 1 (rear b) c

def step (u : Bool) := if u then 4 else 0

def time (x : Row) (o : Int) (T n N r : Nat) (u : Bool) :=
  warm x o T n N r+step u

def data (x : Row) (o : Int) (T n N r : Nat) (u : Bool) :=
  read x o T (time x o T n N r u)

def branch (x : Row) (o : Int) (T n N r : Nat) (u v : Bool) :=
  data x o T n N r u n ^^ v

def field (x : Row) (o : Int) (T n N r : Nat) (c : Bool) : Four :=
  fun u v => observe
    (input x o T n N r (data x o T n N r u) (branch x o T n N r u v) c)
    (origin N) (address x o T n) (date N r) (period n)

variable {x : Row} {o : Int} {T n N r : Nat}

theorem late (x : Row) (o : Int) (T n N r : Nat) (u : Bool) :
    since x o T (n+1)≤time x o T n N r u := by unfold time warm;omega

theorem selected (h : Drifted x o T) (q : 1≤n) (N r : Nat) (u : Bool) :
    visit x o T n N r (data x o T n N r u)=time x o T n N r u := by
  let k := if u then 1 else 0
  have j : k<2^n := by
    have l : 2^1≤2^n := Nat.pow_le_pow_right (by decide) q
    unfold k
    split <;> omega
  have a : since x o T n≤warm x o T n N r := by
    have z := Wire.since_le (x:=x) (o:=o) (T:=T) (n:=n+1) (Nat.le_succ n)
    unfold warm;omega
  have w : data x o T n N r u=Write.Table x o T (warm x o T n N r) k := by
    unfold data time Write.Table
    rw [show step u=4*k by cases u <;> rfl]
  have z := Write.injective h a _ k (index_lt x o T (warm x o T n N r)
    (data x o T n N r u) n) j
    (fun i y => (word h n N r (data x o T n N r u) i y).trans (congrFun w i))
  simp only [visit,z,time,show step u=4*k by cases u <;> rfl]

theorem contact (h : Drifted x o T) (l : 1≤N) (q : 1≤n) (r : Nat) (u v c : Bool) :
    Contact (input x o T n N r (data x o T n N r u) (branch x o T n N r u v) c)
      x (origin N) o (date N r) (time x o T n N r u) T n (branch x o T n N r u v) := by
  have z := loaded h l (fits (branch x o T n N r u v) l) (cost _) n r (data x o T n N r u) c
  rw [supplied,selected h q] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
