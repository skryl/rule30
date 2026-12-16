import Rule30.ForwardLoomBobbinStripeSignal

namespace Rule30.ForwardLoom.Bobbin.Stripe
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

/-! A fixed period before the input, one literal cell per bit,
a high in a fresh group and a self-delimiting program header. -/
def groups (w : Word) := w.length/5+2
def sentinel (w : Word) := 5*(w.length/5+1)+3
def roof (w : Word) : Int := 3731*↑(groups w)
def root (w : Word) := roof w+1+↑(w.length%5)
def select (i : Int) :=
  let k := (i-143).toNat
  5*(k/3731)+(k%3731)/746

def input (w : Word) (j : Nat) := w[j]?.getD false
def present (w : Word) (j : Nat) := input w j || decide (j=sentinel w)
def layer (w : Word) : Row := fun i =>
  base i ^^ (decide (i=pos (select i)) && present w (select i))
def board (w : Word) : Row := fun i =>
  if i<roof w then layer w i
  else if i<root w then decide (i=roof w)
  else Port.header.testBit (i-root w).toNat

theorem address (j : Nat) : select (pos j)=j := by
  let k := (pos j-143).toNat
  have a : k=3731*(j/5)+746*(j%5) := by unfold k pos;omega
  change 5*(k/3731)+(k%3731)/746=j
  omega

theorem endRoom (w : Word) :
    w.length<sentinel w ∧ sentinel w%5=3 ∧ pos (sentinel w)+320<roof w := by
  unfold sentinel roof groups pos
  omega

theorem inside {w : Word} {j : Nat} (h : j≤sentinel w) : pos j+320<roof w := by
  have e := (endRoom w).2.2
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · exact e
  have a := separated _ _ l
  omega

theorem plain {w : Word} {j : Nat} (l : j<w.length) : board w (pos j)=w[j] := by
  have a := (endRoom w).1
  have e := inside (w:=w) (j:=j) (by omega)
  rw [board,if_pos (by omega),layer,virgin,address,present,input,
    List.getElem?_eq_getElem l,decide_eq_false (by omega : j≠sentinel w)]
  simp

theorem west {w : Word} {i : Int} (g : i<143) : board w i=base i := by
  have a : i≠pos (select i) := by unfold pos;omega
  rw [board,if_pos (by unfold roof groups;omega),layer,decide_eq_false a,
    Bool.false_and,Bool.xor_false]

theorem blank (w : Word) (i : Int) (h : root w+21≤i) : board w i=false := by
  have u : roof w<root w := by unfold root;omega
  rw [board,if_neg (by omega),if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : Port.header<2^21)
    (Nat.pow_le_pow_right (by decide) (by omega)))

def Prior (w : Word) (j : Nat) := ∀i,i<j → input w i=false
def Nearest (w : Word) (j : Nat) := j≤sentinel w ∧ Prior w j ∧ present w j=true

theorem inputBound {w : Word} {j : Nat} (v : input w j=true) : j<w.length := by
  apply Classical.byContradiction
  intro g
  rw [input,List.getElem?_eq_none (by omega)] at v
  contradiction

theorem nearest (w : Word) : ∃j,Nearest w j := by
  have find (i : Nat) (l : i≤sentinel w) :
      Prior w i ∨ ∃j,Nearest w j := by
    induction i with
    | zero => exact .inl (by intro;omega)
    | succ i ih =>
      rcases ih (by omega) with h|h
      · cases e : input w i with
        | false =>
          left
          intro z g
          by_cases b : z=i
          · rwa [b]
          exact h _ (by omega)
        | true => exact .inr ⟨i,by omega,h,by simp [present,e]⟩
      exact .inr h
  rcases find _ (Nat.le_refl _) with h|h
  · exact ⟨sentinel w,Nat.le_refl _,h,by simp [present]⟩
  exact h

end Rule30.ForwardLoom.Bobbin.Stripe
