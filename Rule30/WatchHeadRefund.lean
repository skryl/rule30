import Rule30.WatchHeadSlotsFork

/-!
One ordinary block of 46 ticks per transition. At equality the first
unused slot is occupied. Its fee is added to U. If the new address
is 1 the second block increments V. Otherwise it refunds the fee
and releases all occupied slots strictly between zero and the address.
-/
namespace Rule30.HeadRefund
open HeadSlots (State price priceFrom plus minus free)

def fee (i : Nat) := if i=0 then 0 else 2^(i-2)
def wallet (x : Nat) := (x+1)/4
def u (n : Nat) (s : State) := wallet s.slots+plus (n/2)-minus (n/2)
def v (n : Nat) (s : State) := u n s-fee s.gap
def turn (s : State) : State := if s.gap=0 then s.next else ⟨s.phase+1,0⟩

structure Valid (n : Nat) (s : State) : Prop where
  even : n%2=0
  state : s.Valid n
  funds : fee s.gap+minus (n/2)≤wallet s.slots+plus (n/2)

variable {s : State} {n i m x : Nat}

theorem charged (h : 0<i) : 0<fee i := by
  rw [fee,if_neg (by omega)]
  exact Nat.two_pow_pos _

theorem scale (h : 2≤i) : 2^i=4*fee i := by
  rw [fee,if_neg (by omega),show (4:Nat)=2^2 by decide,←Nat.pow_add,
    show 2+(i-2)=i by omega]

theorem value (h : 0<free x) : wallet (x+2^free x)=wallet x+fee (free x) := by
  obtain ⟨k,e⟩ := HeadSlots.index x
  rw [wallet,wallet]
  by_cases a : free x=1
  · rw [a] at e ⊢
    rw [show fee 1=1 by decide]
    simp only [Nat.pow_one] at *
    omega
  rw [scale (by omega : 2≤free x)]
  omega

theorem available (a : Nat) (h : x+1=2^(i+1)*(m+1)) : a+i≤priceFrom a x := by
  induction i generalizing a x with
  | zero =>
    rw [HeadSlots.split,if_pos (by change x+1=2*(m+1) at h;omega)]
    omega
  | succ i ih =>
    have e : x+1=2*(2^(i+1)*(m+1)) := by
      rw [h,Nat.pow_succ,Nat.mul_comm (2^(i+1)) 2,Nat.mul_assoc]
    have z := ih (x:=x/2) (a+1) (by omega)
    rw [HeadSlots.split]
    omega

theorem ready (h : n%2=0) (a : x+1=2^(i+1)*(m+1)) :
    State.Valid ⟨x,i⟩ n := by
  have p : i≤price x := by simpa only [Nat.zero_add] using available 0 a
  refine ⟨⟨m,a⟩,?_⟩
  dsimp only
  rw [minus,if_neg (by omega)]
  omega

theorem Valid.gap (h : Valid n s) :
    v n s+fee s.gap=u n s ∧ s.zero=decide (u n s=v n s) := by
  have := h.funds
  unfold State.zero v u
  refine ⟨by omega,?_⟩
  rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
  by_cases e : s.gap=0
  · rw [e,show fee 0=0 by decide];omega
  have a := charged (show 0<s.gap by omega)
  omega

theorem Valid.issue (h : Valid n s) (e : s.gap=0) :
    Valid n (turn s) ∧ (turn s).slots=s.slots+2^free s.slots ∧
      (turn s).gap=free s.slots ∧ u n (turn s)=u n s+fee (free s.slots) ∧
      v n (turn s)=v n s := by
  have p := h.state.limit
  have g := h.funds
  rw [e,show fee 0=0 by decide] at g
  obtain ⟨a,b,_,_⟩ := h.state.issue e
  rw [turn,if_pos e]
  refine ⟨⟨h.even,h.state.advance,?_⟩,a,b,?_⟩
  · rw [a,b,value (by omega)];omega
  unfold v u
  rw [a,b,value (by omega),e,show fee 0=0 by decide]
  omega

end Rule30.HeadRefund
