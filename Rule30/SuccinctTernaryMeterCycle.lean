import Rule30.SuccinctTernaryMeterMap

/-!
One repeated operation combining physical carry, stored pulses and
three independent inputs. Both intermediate decisions are passed to
later fields, then the marker returns to zero for the next operation.
The pulse count remains the accumulated number of triple products.
-/
namespace Rule30.Succinct.Ternary.Meter.Cycle
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4500

def score (u v w : Word) : Nat → Nat
  | 0 => 0
  | j+1 => score u v w j+(u.bit j && v.bit j && w.bit j).toNat

def small (x : Bool) : Fin 3 := if x then 1 else 0

theorem advance (x y a b z : Bool) (h : x=true → a=true) (d : y=true → b=true) :
    let p := out 0 (triple x y false)
    let q := out p (triple a b z)
    let r := out q (triple false false false)
    let t := out r (triple false false false)
    p=small (x && y) ∧ flag p=0 ∧ (q=2 ↔ (x && y && z)=true) ∧
    flag q=(x && y && z).toNat ∧ flag r=0 ∧ flag t=0 ∧ t=0 := by
  revert h d z b a y x
  decide +kernel

variable (u v w : Word) (j : Nat)

theorem pass (h : incoming (data u v w) (4*j)=0) :
    let s := data u v w
    incoming s (4*j+1)=small (u.bit j && v.bit j) ∧
    (incoming s (4*j+2)=2 ↔ (u.bit j && v.bit j && w.bit j)=true) ∧
    hits s (4*j+1)=hits s (4*j) ∧
    hits s (4*j+2)=hits s (4*j)+(u.bit j && v.bit j && w.bit j).toNat ∧
    incoming s (4*(j+1))=0 ∧
    hits s (4*(j+1))=hits s (4*j)+(u.bit j && v.bit j && w.bit j).toNat := by
  obtain ⟨a,b,c,d⟩ := layout u v w j
  have e := advance _ _ _ _ (w.bit j) (available u j) (available v j)
  obtain ⟨p,l,q,m,n,r,t⟩ := e
  dsimp only
  have k (i : Nat) : hits (data u v w) (i+1)=
      hits (data u v w) i+flag (incoming (data u v w) (i+1)) := rfl
  have f (i : Nat) : incoming (data u v w) (i+1)=
      out (incoming (data u v w) i) (data u v w i) := rfl
  rw [Nat.mul_succ,k (4*j+3),k (4*j+2),k (4*j+1),k (4*j),
    f (4*j+3),f (4*j+2),f (4*j+1),f (4*j),h,a,b,c,d,
    r,n,m,l]
  simp only [Nat.add_zero]
  exact ⟨p,q,trivial,trivial,t,trivial⟩

theorem entry : incoming (data u v w) (4*j)=0 ∧ hits (data u v w) (4*j)=score u v w j := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j h =>
    have a := (pass u v w j h.1).2.2.2.2
    exact ⟨a.1,by rw [a.2,h.2,score]⟩

theorem transfer :
    let s := data u v w
    incoming s (4*j+1)=small (u.bit j && v.bit j) ∧
    (incoming s (4*j+2)=2 ↔ (u.bit j && v.bit j && w.bit j)=true) ∧
    hits s (4*j+1)=score u v w j ∧ hits s (4*j+2)=score u v w (j+1) := by
  obtain ⟨h,e⟩ := entry u v w j
  obtain ⟨p,q,m,n,_⟩ := pass u v w j h
  exact ⟨p,q,m.trans e,by rw [n,e,score]⟩

theorem logic (n : Nat) (x y : Bool) :
    let t := total 0 (triple x y false)
    decide (n=0 ∧ t%4=0)=(decide (n=0) && !(x || y)) ∧
    (decide (0<n) || low 0 (triple x y false))=(decide (0<n) || (x ^^ y)) ∧
    decide (n=0 ∧ t%4=2)=(decide (n=0) && x && y) := by
  cases n <;> cases x <;> cases y <;> exact ⟨rfl,rfl,rfl⟩

theorem issue :
    let s := data u v w
    let n := score u v w j
    gate s (4*j) 0 2=(decide (n=0) && !(u.bit j || v.bit j)) ∧
    gate s (4*j) 0 3=(decide (0<n) || (u.bit j ^^ v.bit j)) ∧
    gate s (4*j) 0 4=(decide (n=0) && u.bit j && v.bit j) := by
  obtain ⟨h,d⟩ := entry u v w j
  have t := fixed (data u v w) (4*j)
  dsimp only [answer] at t
  rw [h,d,(layout u v w j).1] at t
  obtain ⟨x,y,z⟩ := logic (score u v w j) (u.bit j) (v.bit j)
  exact ⟨t.1.trans x,t.2.1.trans y,t.2.2.trans z⟩

end Rule30.Succinct.Ternary.Meter.Cycle
