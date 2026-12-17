import Rule30.TrackQuorumBank

/-! Moving the observed column east can only reduce the register.
At site s(t) the retained width on a physical input is at most
the excess of the eastern edge over s(t). -/
namespace Rule30.TrackQuorum.Bank
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

abbrev Path := Nat → Nat
abbrev Stream := Nat → Bool
def Forward (s : Path) := ∀t,s t≤s (t+1)
def observe (s : Path) (x : Row) : Stream := fun t => run x t (s t)

def state (p : CTS.Program) (s : Path) (f : Stream) : Nat → Nat
  | 0 => initial p >>> s 0
  | t+1 => update (f t) (state p s f t) >>> (s (t+1)-s t)

def full (p : CTS.Program) (s : Path) (f : Stream) (t : Nat) :=
  put (f t) (state p s f t)

def width (p : CTS.Program) (s : Path) (t : Nat) :=
  (Queue.data p).length+1+t-s t

variable {s : Path}

theorem raw (p : CTS.Program) (w : Word) (h : Forward s) (t i : Nat) :
    let x := (Queue.code p).row w
    (state p s (observe s x) t).testBit i=run x t (↑(s t)+i+1) := by
  induction t generalizing i with
  | zero =>
    dsimp only
    rw [state,Nat.testBit_shiftRight,start p w,Int.natCast_add,run]
  | succ t ih =>
    dsimp only
    rw [state,Nat.testBit_shiftRight]
    have q := stepBit (run ((Queue.code p).row w) t) (s t) _ ih (s (t+1)-s t+i)
    rw [show (s t:Int)+↑(s (t+1)-s t+i:Nat)+1=↑(s (t+1))+i+1 by have := h t;omega] at q
    exact q

theorem all (p : CTS.Program) (w : Word) (h : Forward s) (t i : Nat) :
    let x := (Queue.code p).row w
    (full p s (observe s x) t).testBit i=run x t (↑(s t)+i) := by
  dsimp only
  rw [full]
  cases i with
  | zero => rw [head,Int.natCast_zero,Int.add_zero];rfl
  | succ i => rw [next,raw p w h,Int.natCast_add,Int.natCast_one,Int.add_assoc]

theorem fits {u n : Nat} (h : ∀i,n≤i → u.testBit i=false) : u<2^n := by
  have a : u%2^n=u := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases q : i<n
    · rw [decide_eq_true q,Bool.true_and]
    rw [decide_eq_false q,Bool.false_and,h _ (by omega)]
  exact a ▸ Nat.mod_lt u (Nat.two_pow_pos n)

theorem space (p : CTS.Program) (w : Word) (h : Forward s) (t : Nat) :
    let x := (Queue.code p).row w
    state p s (observe s x) t<2^(width p s t) := by
  apply fits
  intro i l
  rw [raw p w h]
  have r : ∀j>Queue.stop p,((Queue.code p).row w) j=false := by
    intro j g
    rw [Queue.encoded,Queue.outside p w _ (.inr g)]
  have a := (Pulse.dark r t).2 (↑(s t)+↑i+1-↑t)
    (by unfold width at l;unfold Queue.stop;omega)
  rw [Ruler.frame,Int.sub_add_cancel] at a
  exact a

theorem previous {u v : Stream} (p : CTS.Program) (s : Path) {t : Nat}
    (h : ∀i,i<t → u i=v i) : state p s u t=state p s v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [state,state,h _ (by omega),ih (fun i l => h i (by omega))]

end Rule30.TrackQuorum.Bank
