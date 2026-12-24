import Rule30.Plan.Packed

/-!
A west-moving gate. The only inputs are initial Boolean cells.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The common western profile has a five-cell suffix.
Index zero is immediately west of the contact. -/
def west (j : Nat) :=
  if j<5 then (0xC : Nat).testBit j
  else (0x1fa4b6a2bacc68301 : Nat).testBit ((j-5)%65)

def Wall (x : Row) (o : Int) := ∀j : Nat,x (o-1-↑j)=west j

def gate (a : Nat) := (0x2138213a2138313a : Nat).testBit (a%64)

def word (x : Row) (o : Int) (n : Nat) := pack (fun i => x (o+↑i)) n

def evolve (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => update 1 (evolve x t)

theorem periodic {i j : Nat} (a : 5≤i) (b : 5≤j) (h : i%65=j%65) :
    west i=west j := by
  rw [west,west,if_neg (by omega),if_neg (by omega),show (i-5)%65=(j-5)%65 by omega]

theorem clock (x : Row) (o : Int) (w n : Nat)
    (h : ∀i<n,w.testBit i=x (o+↑i))
    (t i : Nat) (l : i+2*t<n) :
    (evolve w t).testBit i=Rule30.run x t (o+↑i+↑t) := by
  induction t generalizing i with
  | zero =>
    rw [evolve,Rule30.run,show o+↑i+↑(0:Nat)=o+↑i by omega]
    exact h _ (by omega)
  | succ t ih =>
    have q := update_bit (L:=1) (i:=i) (j:=0) (evolve w t)
    simp only [bit,Nat.one_mul,Nat.add_zero] at q
    rw [evolve,q,Rule30.run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      show o+↑i+↑(t+1 : Nat)-1=o+↑i+↑t by omega,
      show o+↑(i+1 : Nat)+↑t=o+↑i+↑(t+1 : Nat) by omega,
      show o+↑(i+2 : Nat)+↑t=o+↑i+↑(t+1 : Nat)+1 by omega]

theorem takeWord (x : Row) (o : Int) (n i : Nat) (l : i<n) :
    (word x o n).testBit i=x (o+↑i) := by
  rw [word,pack_bit,decide_eq_true l,Bool.true_and]

theorem short (x : Row) (o : Int) :
    word x o 8%64=word x o 6 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 64=2^6 from rfl,Nat.testBit_mod_two_pow,word,word,pack_bit,pack_bit]
  by_cases h : i<6
  · rw [decide_eq_true h,decide_eq_true (show i<8 by omega)];rfl
  rw [decide_eq_false h,Bool.false_and,Bool.false_and]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
