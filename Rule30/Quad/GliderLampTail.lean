import Rule30.Quad.GliderLampRoute

/-! Backward synchronization from a return landing fixes the absolute
phase of the initial exterior for every valid program. -/
namespace Rule30.Quad.Glider.Lamp
open Motion (Tailed)
open ReturnMemory (destination)
open Branch (Program valid)

def outward (x : Row) (j : Int) (n : Nat) := x (j-↑n)

theorem inverse (x : Row) (j : Int) (n : Nat) :
    Latched.pairs (outward (step x) j) (x j,x (j+1)) n =
      (x (j-↑n),x (j-↑n+1)) := by
  induction n with
  | zero => simp [Latched.pairs]
  | succ n h =>
    rw [Latched.pairs,h]
    change (localRule (step x (j-↑n)) (x (j-↑n)) (x (j-↑n+1)),x (j-↑n))=_
    rw [step,Courier.cancel,show j-↑(n+1:Nat)=j-↑n-1 by omega,Int.sub_add_cancel]

theorem earlier {x : Row} {j : Int} {a : Nat} (h : Tailed (outward (step x) j) a) :
    Tailed (outward x j) (a+144) := by
  intro i
  have g := Latched.track _ (x j,x (j+1)) a h i
  rw [inverse] at g
  exact congrArg Prod.fst g

theorem backwards {x : Row} {j : Int} {a : Nat} (t : Nat)
    (h : Tailed (outward (run x t) j) a) : Tailed (outward x j) (a+144*t) := by
  induction t generalizing a with
  | zero => exact h
  | succ t ih =>
    rw [show a+144*(t+1)=a+144+144*t by omega]
    exact ih (earlier h)

theorem runway (m : Nat) : Tailed (FastReturn.rail destination m) (296+1446*m) := by
  induction m with
  | zero => exact fun _ => rfl
  | succ m h =>
    rw [show 296+1446*(m+1)=296+1446*m+144*10+6 by omega]
    exact (h.code_of FastReturn.glide).place_of FastReturn.shoulder

theorem repeat_col (n k : Nat) (h : 296≤n) : Latched.col (n+816*k) 0=Latched.col n 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n+816*(k+1)=n+816*k+816 by omega,Latched.col,Latched.periodic _ (by omega)]
    exact ih

def low (t : Nat) : Int := -296-816*(9*↑(handover t)+60)
def left (k : Int) := Latched.col (-k).toNat 0

theorem fixed {x : Row} {b : Bool} {t : Nat}
    (h : FastReturn.Ready (run x (handover t)) (hops t) b) (k : Int) (e : k≤low t) :
    x k=left k := by
  let m := hops t
  have a : Tailed (outward (run x (handover t)) (6*↑m)) (296+1446*m) := by
    have z : outward (run x (handover t)) (6*↑m)=FastReturn.rail destination m :=
      funext h.left
    rw [z]
    exact runway m
  let i := (low t-k).toNat
  have g := backwards (handover t) a i
  rw [outward,show 6*↑m-↑(296+1446*m+144*handover t+i:Nat)=k by
    unfold i m low hops at *;omega] at g
  rw [g,left,show (-k).toNat=296+i+816*(9*handover t+60) by unfold i low at *;omega,
    repeat_col _ _ (by omega)]

theorem tails {w : Program} {q : Bool} (v : valid q w) (k : Int) :
    (k≤low (Branch.ticks w) → seed w q k=left k) ∧
    (source w+42≤k → seed w q k=false) := by
  refine ⟨fixed (reaches v) k,?_⟩
  intro h
  rw [seed,if_neg (by omega),if_neg (by omega)]

theorem period (k : Int) (e : k≤-296) : left (k-816)=left k := by
  unfold left Latched.col
  rw [show (-(k-816)).toNat=(-k).toNat+816 by omega,Latched.periodic _ (by omega)]

end Rule30.Quad.Glider.Lamp
