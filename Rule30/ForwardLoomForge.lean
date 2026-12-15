import Rule30.HiddenTile
import Rule30.Plan.Packed
import Rule30.Simulation

/-! Seven mutually compatible clock strips. Four carry two independent
inputs. The fifth is available after a single-site output intervention.
Two further strips transfer the second digit to the same sensor. -/
namespace Rule30.ForwardLoom.Forge
open Plan.Packed

abbrev Block := Fin 7
abbrev Line := Int → Block
def period := 272
def port (j : Int) := 272*j
def block (a b : Bool) : Block :=
  if a then if b then 3 else 2 else if b then 1 else 0

def relay (b : Bool) : Block := if b then 6 else 5

def seed (v : Block) : Nat :=
  match v.val with
  | 0 => 0x50daf152e2118c38af150e2118c3884630e2118c3884630e2118c3884630e213deca
  | 1 => 0x50daf150e2118c38af150e2118c3884630e2118c3884630e2118c3884630e213deca
  | 2 => 0xb4f7b82f3deca50daf150e2118c3884630e2118c3884630e2118c3884630e213deca
  | 3 => 0xb4f7b82d3deca50daf150e2118c3884630e2118c3884630e2118c3884630e213deca
  | 4 => 0xb4f7b82d352ca50daf150e2118c3884630e2118c3884630e2118c3884630e213deca
  | 5 => 0x50d471b9e213deca50daf152e2118c38af1b9d6b26d0d47294fd2cab4f7b82f3deca
  | _ => 0x50d471b9e213deca50daf150e2118c38af1b9d6b26d0d47294fd2cab4f7b82f3deca

def walk (v : Block) : Nat → Nat
  | 0 => seed v
  | n+1 =>
    let z := walk v n
    HiddenTile.tick (join 1 272 z z) % 2^272

def clock (v : Block) (t : Nat) := walk v (t%17)
def pair (u v : Block) (t : Nat) := join 1 272 (clock u t) (clock v t)

set_option maxHeartbeats 5000000 in
private theorem compatible : ∀u v,∀t : Fin 17,
    clock u (t.val+1)=HiddenTile.tick (pair u v t.val) % 2^272 := by decide +kernel

theorem cycle (u v : Block) (t : Nat) :
    clock u (t+1)=HiddenTile.tick (pair u v t) % 2^272 := by
  have h := compatible u v ⟨t%17,by omega⟩
  simp only [pair,clock,Nat.mod_mod,show (t%17+1)%17=(t+1)%17 by omega] at h ⊢
  exact h

def lane (s : Line) (t : Nat) (i : Int) :=
  (clock (s (-(i/272))) t).testBit (i%272).toNat

def now (s : Line) (t : Nat) : Row := fun i => lane s t (i+244-↑t)
def row (s : Line) := now s 0

variable (s : Line) (t : Nat) (i : Int)

theorem near (j : Nat) (h : j<272) (u v : Block) :
    (pair u v t).testBit j=(clock u t).testBit j := by
  simpa [bit,pair] using
    (join_left (j:=0) (L:=1) (x:=clock u t) (y:=clock v t) (by decide) h)

theorem far (j : Nat) (h : 272≤j) (u v : Block) :
    (pair u v t).testBit j=(clock v t).testBit (j-272) := by
  simpa [bit,pair] using
    (join_right (j:=0) (L:=1) (x:=clock u t) (y:=clock v t) h)

theorem window (k : Nat) (e : k<272) :
    lane s t (i+↑k) =
      (pair (s (-(i/272))) (s (-(i/272+1))) t).testBit ((i%272).toNat+k) := by
  rw [lane]
  by_cases p : (i%272).toNat+k<272
  · rw [near _ _ p,show (i+↑k)/272=i/272 by omega,
      show ((i+↑k)%272).toNat=(i%272).toNat+k by omega]
  rw [far _ _ (by omega),show (i+↑k)/272=i/272+1 by omega,
    show ((i+↑k)%272).toNat=(i%272).toNat+k-272 by omega]

set_option exponentiation.threshold 512 in
theorem next (i : Int) :
    lane s (t+1) i=localRule (lane s t i) (lane s t (i+1)) (lane s t (i+2)) := by
  have a := window s t i 1 (by decide)
  have b := window s t i 2 (by decide)
  simp only [Int.natCast_one] at a
  rw [show (↑(2:Nat):Int)=2 by decide] at b
  rw [lane,cycle _ (s (-(i/272+1))),Nat.testBit_mod_two_pow,
      decide_eq_true (show (i%272).toNat<272 by omega),Bool.true_and,HiddenTile.tick_bit]
  rw [a,b,near t _ (by omega)]
  rfl

theorem orbit : run (row s) t=now s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    simp only [run,ih,step,now]
    rw [next]
    congr 2 <;> omega

end Rule30.ForwardLoom.Forge
