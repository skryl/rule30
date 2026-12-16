import Rule30.PentaPostWest

/-! A bounded-time departure from the inverse problem can be
implemented by buffering a bounded number of western cells. -/
namespace Rule30.Penta.Post
set_option Elab.async false
namespace Buffer
open Plan.Packed (pack pack_bit pack_lt)
variable {x y : Row} {d k t i : Nat}

def cells (x : Row) (d k : Nat) :=
  pack (fun i => x (-↑d+↑i+1)) (2*k)

theorem bound (x : Row) (d k : Nat) : cells x d k < 2^(2*k) := pack_lt _ _

theorem equal : cells x d k=cells y d k ↔
    ∀z:Int, -↑d<z → z≤ -↑d+2*k → x z=y z := by
  constructor
  · intro e z l u
    let i := (z+d-1).toNat
    have b := congrArg (fun j : Nat => j.testBit i) e
    simp only [cells,pack_bit,decide_eq_true (by unfold i;omega : i<2*k),
      Bool.true_and,show -↑d+↑i+1=z by unfold i;omega] at b
    exact b
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [cells,cells,pack_bit,pack_bit]
  by_cases e : i<2*k
  · rw [h _ (by omega) (by omega)]
  rw [decide_eq_false e];rfl

theorem next (h : cells x d k=cells y d k) (a : x (-↑d)=y (-↑d)) :
    cells x (d+1) k=cells y (d+1) k := by
  apply equal.mpr
  intro z l u
  by_cases e : z= -↑d
  · exact e.symm ▸ a
  exact equal.mp h z (by omega) (by omega)

theorem cone (x y : Row) (z : Int) (t : Nat)
    (h : ∀i, z-t≤i → i≤z+t → x i=y i) : run x t z=run y t z := by
  induction t generalizing z with
  | zero => exact h z (by omega) (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih (z-1) (fun i a b => h i (by omega) (by omega)),
      ih z (fun i a b => h i (by omega) (by omega)),
      ih (z+1) (fun i a b => h i (by omega) (by omega))]

theorem delta (h : cells x d k=cells y d k) (l : t≤k) :
    (run x t (↑t-↑d) ^^ x (-↑d))=(run y t (↑t-↑d) ^^ y (-↑d)) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have g := equal.mp h
    rw [run,run,step,step,localRule,localRule,show ↑(t+1)-(d:Int)-1=↑t-d by omega,
      cone x y (↑(t+1)-↑d) t (fun i a b => g i (by omega) (by omega)),
      cone x y (↑(t+1)-↑d+1) t (fun i a b => g i (by omega) (by omega))]
    have swap (a b c : Bool) : ((a ^^ c) ^^ b)=((a ^^ b) ^^ c) := by
      cases a <;> cases b <;> cases c <;> rfl
    rw [swap,swap (run y _ _),ih (by omega)]

theorem back (a : Clear x) (c : Clear y) (h : cells x d k=cells y d k) (l : t≤k)
    (e : polarity (trace x) d t=polarity (trace y) d t) :
    polarity (trace x) d 0=polarity (trace y) d 0 := by
  have r := delta h l
  rw [←exact a,←exact c,←word_at a,←word_at c,word,word,read,read,read,read,e] at r
  have cancel (a b c : Bool) : ((a ^^ b) ^^ (a ^^ c))=(b ^^ c) := by
    cases a <;> cases b <;> cases c <;> rfl
  rw [cancel,cancel,Bool.xor_right_inj] at r
  exact r

end Buffer
end Rule30.Penta.Post
