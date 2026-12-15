import Rule30.WatchHeadCanalLaneGrowthSource
import Rule30.WatchHeadCanalLaneGrowthVeto

/-! Two input letters placed at the actual first two data taps.
The first letter selects which of two adjacent cells is tap 4.
Everything else uses the same finite strip and fixed backgrounds. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
open Compass.Pulse (Word)
open Packet

def pin (a : Bool) := if a then 12 else 11
def firstWord (a : Bool) := if a then seed else seed ^^^ 2^17
def upper (a b : Bool) := if b then firstWord a ^^^ 2^(pin a) else firstWord a
def base (n : Nat) (a : Bool) :=
  if a then board 0 n true else flip (board 0 n true) (root 0 n+17)
def place (n : Nat) (a b : Bool) :=
  if b then flip (base n a) (root 0 n+↑(pin a)) else base n a

variable (n : Nat) (a b : Bool)

theorem pinBounds : 11≤pin a ∧ pin a≤12 := by cases a <;> decide

theorem high : High (place n a b) (root 0 n) 0 (upper a b) := by
  have k : High (board 0 n true) (root 0 n) 0 seed := by
    rw [board,if_pos rfl];exact surface 0 n
  have h : High (base n a) (root 0 n) 0 (firstWord a) := by
    cases a
    · exact k.change (j:=17) (by decide)
    rw [base,if_pos rfl,firstWord,if_pos rfl];exact k
  cases b
  · rw [place,if_neg (by decide),upper,if_neg (by decide)];exact h
  rw [place,if_pos rfl,upper,if_pos rfl]
  exact h.change (j:=pin a) (by have := pinBounds a;omega)

theorem low (i : Int) (h : i≠root 0 n+17) (g : i≠root 0 n+↑(pin a)) :
    place n a b i=board 0 n true i := by
  have p : base n a i=board 0 n true i := by
    cases a
    · rw [base,if_neg (by decide),flip,trial,if_neg h]
    rw [base,if_pos rfl]
  cases b
  · rw [place,if_neg (by decide),p]
  rw [place,if_pos rfl,flip,trial,if_neg g,p]

theorem west (i : Int) (h : i<root 0 n) :
    place n a b i=board 0 n true i := low n a b i (by omega) (by omega)

theorem location : root 0 n=site n+2552946 := by
  unfold root station site distance
  rw [show T 0=63810 from rfl]
  omega

theorem bottom : Lower (place n a b) (site n) 0 := by
  intro i
  rw [west n a b _ (by rw [location];omega)]
  exact Lane.bottom 0 n true i

theorem original :
    place n a b (root 0 n+17)=a ∧ place n a b (root 0 n+↑(pin a))=(!b) := by
  rw [show (17:Int)=↑(17:Nat) by rfl,high,high]
  cases a <;> cases b <;> decide +kernel

theorem layout :
    place n a b=trial (trial (board 0 n true) (root 0 n+17) a)
      (root 0 n+↑(pin a)) (!b) := by
  have h := pinBounds a
  funext i
  by_cases e : i=root 0 n+↑(pin a)
  · rw [e,(original n a b).2,trial,if_pos rfl]
  rw [trial,if_neg e]
  by_cases q : i=root 0 n+17
  · rw [q,(original n a b).1,trial,if_pos rfl]
  rw [trial,if_neg q,low _ _ _ _ q e]

theorem negative : place n false false=edit 0 n 1 0 := by
  rw [edit,(pins 0 n).1,Int.natCast_zero,Int.add_zero,run]
  rfl

def outside : Period := ⟨List.ofFn fun i : Fin 36 => rail 0 (21+i.val),by simp⟩
def code (n : Nat) : Encoding where
  left := wall
  right := outside
  start _ := site n+1
  data w := List.ofFn fun i : Fin 2552966 =>
    place n (pick w) (pick w.tail) (site n+1+↑i.val)

theorem installed : (code n).row [a,b]=place n a b := by
  have l := location n
  funext i
  rw [Encoding.row]
  dsimp only [code,show pick [a,b]=a from rfl,show pick [a,b].tail=b from rfl]
  by_cases h : i≤site n
  · rw [if_pos (by omega),wall_read]
    have p := bottom n a b (site n+1-i-1).toNat
    rw [show site n-↑(site n+1-i-1).toNat=i by omega] at p
    exact p.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show site n+1+↑(i-(site n+1)).toNat=i by omega]
    rfl
  rename_i e
  simp only [List.length_ofFn] at e ⊢
  have g : i=root 0 n+↑(i-root 0 n).toNat := by omega
  have p := high n a b (i-root 0 n).toNat
  rw [←g,body,if_neg (by omega)] at p
  rw [p]
  simp only [outside,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  exact railEq rfl (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
