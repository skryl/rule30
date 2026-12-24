import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightDistance

/-!
The east word grows by exactly nine bits per turn and never identifies two inputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Top (x : Row) (r : Int) := x r=true ∧ ∀i>r,x i=false

def Split (x y : Row) (r : Int) := x r≠y r ∧ ∀i>r,x i=y i

variable {x y : Row} {r : Int} {u v : Nat}

theorem speed (h : Top x r) (t : Nat) : Top (Rule30.run x t) (r+↑t) := by
  induction t with
  | zero => simpa [Rule30.run] using h
  | succ t ih =>
    rw [show r+↑(t+1 : Nat)=r+↑t+1 by omega,Rule30.run]
    constructor
    · rw [Rule30.step,show r+↑t+1-1=r+↑t by omega,ih.1,ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl
    intro i l
    rw [Rule30.step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem growing (q : Nat) (h : u.testBit q=true) (a : ∀i>q,u.testBit i=false)
    (j : Nat) :
    (history u j).testBit (q+9*j)=true ∧
      ∀i>q+9*j,(history u j).testBit i=false := by
  have b : Top (seed u) (↑q) := by
    refine ⟨((launch _).1 q).trans h,?_⟩
    intro i l
    rw [show i=↑i.toNat by omega,(launch _).1]
    exact a _ (by omega)
  have z := speed b (8*j)
  have g := (orbit (placed u) j).2
  constructor
  · rw [←g,show (0:Int)-↑j+↑(q+9*j : Nat)=↑q+↑(8*j : Nat) by omega]
    exact z.1
  intro i l
  rw [←g]
  exact z.2 _ (by omega)

theorem diverge (h : Split x y r) (t : Nat) :
    Split (Rule30.run x t) (Rule30.run y t) (r+↑t) := by
  induction t with
  | zero => simpa [Rule30.run] using h
  | succ t ih =>
    rw [show r+↑(t+1 : Nat)=r+↑t+1 by omega,Rule30.run,Rule30.run]
    constructor
    · rw [Rule30.step,Rule30.step,localRule,localRule,show r+↑t+1-1=r+↑t by omega,
        ih.2 (r+↑t+1) (by omega),ih.2 (r+↑t+1+1) (by omega)]
      exact fun q => ih.1 (Bool.xor_left_inj.mp q)
    intro i l
    rw [Rule30.step,Rule30.step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]

theorem last (a : u≠v) (n : Nat) (h : ∀i≥n,u.testBit i=v.testBit i) :
    ∃i,u.testBit i≠v.testBit i ∧ ∀j>i,u.testBit j=v.testBit j := by
  induction n with
  | zero => exact False.elim (a (Nat.eq_of_testBit_eq (fun i => h i (Nat.zero_le _))))
  | succ n ih =>
    by_cases l : u.testBit n=v.testBit n
    · apply ih
      intro i e
      rcases Nat.eq_or_lt_of_le e with rfl|g
      · exact l
      exact h i g
    exact ⟨n,l,h⟩

theorem injective (j : Nat) (h : history u j=history v j) : u=v := by
  by_cases e : u=v
  · exact e
  have a (i : Nat) (l : u+v≤i) : u.testBit i=v.testBit i := by
    have w : i<2^i := Nat.lt_two_pow_self
    rw [Nat.testBit_lt_two_pow (by omega),Nat.testBit_lt_two_pow (by omega)]
  obtain ⟨q,b,l⟩ := last e _ a
  have s : Split (seed u) (seed v) q := by
    constructor
    · rw [(launch _).1,(launch _).1]
      exact b
    intro i u
    rw [show i=↑i.toNat by omega,(launch _).1,(launch _).1]
    exact l _ (by omega)
  have z := (diverge s (8*j)).1
  have g := ((orbit (placed u) j).2 (q+9*j)).trans
    ((congrArg (fun a : Nat => a.testBit (q+9*j)) h).trans ((orbit (placed v) j).2 _).symm)
  rw [show (0:Int)-↑j+↑(q+9*j : Nat)=↑q+↑(8*j : Nat) by omega] at g
  exact False.elim (z g)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
