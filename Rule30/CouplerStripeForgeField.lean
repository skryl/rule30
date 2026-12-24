import Rule30.CouplerStripeForgeEast

/-! Join the launchers inside a finite patch. The carrier in the
middle is periodic with period six. Both exterior regions use the
same stationary alternating pattern. -/
namespace Rule30.WriteChain.Forge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Center.Reverse (word)

def shift (x : Row) (d : Int) : Row := fun j => x (d+j)
def delay (n a b : Nat) := charge n a+b
def fixed (b : Nat) := base (slot b)
def center (n a b : Nat) := fixed b+origin (delay n a b)
def endAt (n a b : Nat) := center n a b+limit n+5
def front (a b : Nat) := pulse (form (slot b)).alternate (digit a)
def plant (n a b : Nat) : Row := fun j =>
  if j<↑(center n a b)-12 then west (slot b) j else
  if j<endAt n a b then front a b (j-↑(center n a b)) else
  if j=endAt n a b then !stripe j else stripe j
def initial (n a b : Nat) := shift (run (plant n a b) 4) (fixed b)

theorem shifted (x : Row) (d : Int) (t : Nat) :
    run (shift x d) t=shift (run x t) d := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    rw [run,ih,run]
    simp only [step,shift]
    congr 2 <;> omega

theorem evenStripe (i j : Int) (h : i%2=0) : stripe (i+j)=stripe j := by
  simp [stripe]
  omega

theorem size (n a b : Nat) :
    10≤fixed b ∧ fixed b≤16 ∧ fixed b%2=0 ∧
    390≤center n a b ∧ center n a b+117≤endAt n a b := by
  have p := offset (slot b)
  have q := charged n a
  have l := bounds n
  have e : fixed b%2=0 := by unfold fixed base;omega
  unfold fixed at e
  unfold endAt center origin delay fixed
  omega

theorem align (n a b : Nat) :
    (center n a b+(form (slot b)).offset)%6=
      if (form (slot b)).alternate then 2 else 0 := by
  have c := charged n a
  rw [←(offset (slot b)).2.2]
  unfold center fixed origin delay slot
  dsimp only
  omega

theorem left (n a b : Nat) : Near (plant n a b) (west (slot b)) (↑(center n a b)-13) :=
  fun _ l => if_pos (by omega)

private theorem wordEq {x y : Row} {d : Int} (h : Near x y d)
    (j : Int) (m : Nat) (l : j+↑m≤d+1) : word x j m=word y j m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => rw [word,word,h _ (by omega),ih _ (by omega)]

theorem launched (n a b : Nat) : Start (plant n a b) (endAt n a b) := by
  have s := size n a b
  have l := left n a b
  have g := inverse (slot b)
  refine ⟨⟨?_,?_⟩,alternating,by decide,?_,?_⟩
  · rw [plant,if_neg (by omega),if_neg (by omega),if_pos rfl];simp
  · intro j h
    rw [plant,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  · intro j h
    rw [l _ (by omega),g.2.2.1 _ h]
  rw [wordEq l 1 10 (by omega)]
  exact g.2.2.2

theorem rightSide (n a b : Nat) (j : Int) (l : -20≤j) (r : j≤↑(limit n)+4) :
    plant n a b (↑(center n a b)+j)=front a b j := by
  have s := size n a b
  rw [plant]
  split
  · rename_i p
    rw [west,if_neg (by omega),if_neg (by omega),front,pulse,if_pos (by omega)]
    have e := align n a b
    rw [Duplex.carrier,Duplex.carrier]
    apply congrArg (fun k : Int => decide (k=2 ∨ k=4))
    cases h : (form (slot b)).alternate <;> simp [h] at e ⊢ <;> omega
  rw [if_pos (by unfold endAt;omega),show (↑(center n a b):Int)+j-↑(center n a b)=j by omega]

end Rule30.WriteChain.Forge
