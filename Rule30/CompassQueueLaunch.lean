import Rule30.CompassQueueFirst

/-!
The stream uses the linear time rank+1. The short and long
deletions both end exactly at the launch for the surviving queue.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue
open Pulse (Word)

def launch (j : Nat) (w : Word) := rank j w+1
def skip (j : Nat) (b : Bool) := if b then 2^j else 2^j+2^(j+1)

theorem formula (j : Nat) (w : Word) :
    launch j w=2^j*(body w+1) := scaled j w

theorem aligned (j : Nat) (w : Word) : 2^j ∣ launch j w := by
  rw [formula];exact Nat.dvd_mul_right ..

theorem vacant (j : Nat) : launch j []=2^j := by simp [formula,body]

theorem range (j : Nat) (w : Word) : 0<launch j w ∧ launch j w≤2^(limit j w) :=
  ⟨Nat.succ_pos _,below j w⟩

theorem positive (j : Nat) (b : Bool) : 0<skip j b := by
  have := Nat.two_pow_pos j
  unfold skip;split <;> omega

theorem pop (j : Nat) (b : Bool) (w : Word) :
    launch j (b::w)+skip j b=launch (j+3) w := by
  rw [formula,formula,Nat.pow_add 2 j 3,body,Nat.mul_assoc,
    show 2^3=8 from rfl,skip,Nat.pow_succ]
  cases b <;> simp [Bool.toNat,Nat.mul_add] <;> omega

theorem pause (j : Nat) (w : Word) :
    launch j (false::w)+2^j=2^(j+1)*(2*(1+2*body w)+1) := by
  rw [formula,body,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_succ]
  congr 1
  simp [Bool.toNat];omega

theorem repeated (j : Nat) : 2^j+2^j=2^(j+1) := by rw [Nat.pow_succ];omega

theorem added (j : Nat) (u v : Word) :
    launch j (u++v)=2^(limit j u)*body v+launch j u := by
  rw [launch,launch,extend,Nat.add_comm (rank j u),Nat.add_assoc]

namespace Panel
variable (q : Panel)

def deck (j : Nat) (w : Word) := q.stream (launch j w)

theorem touched (j : Nat) (w : Word) : q.touch (q.deck j w) j := by
  rw [deck,formula,←twice w]
  exact q.tagged ..

theorem nextRay (j : Nat) (w : Word) :
    q.deck (j+3) w (q.tap (j+1))=false ∧ q.deck (j+3) w (q.tap (j+2))=false := by
  have u := ((q.blank _ _).mp (q.touched (j+3) w).1).2
  have a := q.geometry (j+1)
  have b := q.geometry (j+2)
  exact ⟨u _ (q.decreasing (by omega)) (by omega),u _ (q.decreasing (by omega)) (by omega)⟩

theorem advance (j : Nat) (b : Bool) (w : Word) :
    q.after (q.deck j (b::w)) (skip j b)=q.deck (j+3) w := by
  rw [deck,q.clock,pop,deck]

end Panel
end Rule30.Rotor.Front.Pair.Compass.Queue
