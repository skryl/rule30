import Rule30.CouplerCellResult
import Rule30.Packet

/-! Four alternating output bits determine an earlier bit. A right
alternating half-line therefore has an exact inverse boundary speed. -/
namespace Rule30.Coupler.Stripe
open Center.Reverse (word short)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y z : Row} {a b i : Int} {m n t : Nat}

def Alt (z : Row) := ∀i,z (i+1)=(!z i)
def Tail (x z : Row) (b : Int) := ∀i,b≤i → x i=z i
def Match (x y : Row) (a : Int) (m : Nat) := ∀i,a≤i → i<a+↑m → x i=y i

theorem Alt.left (h : Alt z) (i : Int) : z (i-1)=(!z i) := by
  have e := h (i-1)
  rw [Int.sub_add_cancel] at e
  exact by rw [e,Bool.not_not]

theorem Alt.two (h : Alt z) (i : Int) : z (i+2)=z i := by
  rw [show i+2=i+1+1 by omega,h _,h _,Bool.not_not]

theorem Alt.four (h : Alt z) (i : Int) : z (i+4)=z i := by
  rw [show i+4=i+2+2 by omega,h.two,h.two]

theorem Alt.stable (h : Alt z) : step z=z := by
  funext i
  rw [step,h.left,h i]
  cases z i <;> rfl

private theorem table : ∀p q r s u v w : Bool,
    localRule p q r=(!w) → localRule q r s=w →
    localRule r s u=(!w) → localRule s u v=w → p=w := by decide +kernel

theorem recover (h : Alt z) (e : Match (step x) z (i+1) 4) : x i=z i := by
  have u := e (i+1) (by omega) (by omega)
  have v := e (i+2) (by omega) (by omega)
  have w := e (i+3) (by omega) (by omega)
  have r := e (i+4) (by omega) (by omega)
  rw [step,Int.add_sub_cancel,h i,show i+1+1=i+2 by omega] at u
  rw [step,show i+2-1=i+1 by omega,show i+2+1=i+3 by omega,h.two] at v
  have j : z (i+3)=(!z i) := by rw [show i+3=i+1+2 by omega,h.two,h i]
  rw [step,show i+3-1=i+2 by omega,show i+3+1=i+4 by omega,
    j] at w
  rw [step,show i+4-1=i+3 by omega,h.four] at r
  exact table _ _ _ _ _ _ _ u v w r

theorem shift (h : Alt z) : Tail (step x) z (b+1) ↔ Tail x z b := by
  constructor
  · intro p i e
    exact recover h (fun j u _ => p j (by omega))
  intro p i e
  rw [step,p _ (by omega),p _ (by omega),p _ (by omega)]
  exact congrFun h.stable i

theorem advance (h : Alt z) : Tail (run x t) z (b+↑t) ↔ Tail x z b := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run,show b+↑(t+1:Nat)=b+↑t+1 by omega,shift h,ih]

theorem pulls (h : Alt z) (e : Tail (run x t) z b) : Tail x z (b-↑t) :=
  (advance h).mp (by rwa [Int.sub_add_cancel])

end Rule30.Coupler.Stripe
