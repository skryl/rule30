import Rule30.DoubleRelayBobbinTrackPulseLoopStation
import Rule30.DoubleRelayBobbinTrackPulseGapPins

/-! One literal input bit and two site-three replacements. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Loop
open Plan Packet
set_option Elab.async false

def word (a : Bool) := if a then 281358 else 281350
def bits (a : Bool) := List.ofFn fun i : Fin 44 => (word a).testBit (i.val+2)
def input (a : Bool) := (code false).row (bits a)
def Seed (a : Bool) (x : Row) := (plan false).Installed x ∧ Has x 1 46 (word a)

theorem raw (a : Bool) (i : Nat) :
    input a (3+i)=(if i<44 then (word a).testBit (i+2) else false) := by
  rw [input,read,bits]
  by_cases e : i<44
  · rw [List.getElem?_eq_getElem (by simpa),List.getElem_ofFn,if_pos e]
    rfl
  rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt e),if_neg e]
  rfl

theorem ready (a : Bool) : Seed a (input a) := by
  have v := loaded false (bits a)
  refine ⟨v,?_⟩
  intro i l
  by_cases u : i<2
  · have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl <;> cases a
    · exact v.2.1.symm
    · exact v.2.1.symm
    · exact v.2.2.symm
    · exact v.2.2.symm
  rw [show (1:Int)+i=3+↑(i-2) by omega,raw,if_pos (by omega),Nat.sub_add_cancel (by omega)]

theorem inputBit (a : Bool) : input a 4=a := by
  rw [show (4:Int)=3+↑(1:Nat) by decide,raw]
  cases a <;> rfl

theorem common (a b : Bool) (i : Int) (l : i≠4) : input a i=input b i := by
  by_cases e : i<3
  · rw [input,input,literal,literal]
    simp [board,e]
  rw [show i=3+↑(i-3).toNat by omega,raw,raw]
  split
  · exact (by decide +kernel : ∀u v : Bool,∀k : Fin 44,k.val≠1 →
      (word u).testBit (k.val+2)=(word v).testBit (k.val+2))
      a b ⟨(i-3).toNat,by omega⟩ (show (i-3).toNat≠1 by omega)
  rfl

def request (n : Nat) := if n=2 then 20 else if n=20 then 57 else 0

def branch (x : Row) (b c : Bool) : Nat → Row
  | 0 => x
  | i+1 => Carrier.setAt b c (request (i+1)) (step (branch x b c i))

theorem clean (x : Row) (b c : Bool) (t : Nat) (i : Int)
    (h : i≠3 ∨ (t+1≠2 ∧ t+1≠20)) :
    branch x b c (t+1) i=step (branch x b c t) i := by
  by_cases d : t+1=2
  · have u : i≠3 := by omega
    have j : t=1 := by omega
    subst t
    rw [branch]
    change write _ b i=_
    exact if_neg u
  by_cases e : t+1=20
  · have u : i≠3 := by omega
    have j : t=19 := by omega
    subst t
    rw [branch]
    change write _ c i=_
    exact if_neg u
  rw [branch,Carrier.setAt,request,if_neg d,if_neg e,if_neg (by decide),if_neg (by decide)]

theorem follows (x : Row) (b c : Bool) : (plan false).Follows (branch x b c) := by
  refine ⟨fun t i l => clean _ _ _ _ _ (Or.inl (by omega)),?_⟩
  intro t a i _
  apply clean
  right
  constructor
  · intro h
    exact a (Or.inr ⟨_,ask false 0,h⟩)
  intro h
  exact a (Or.inr ⟨_,ask false 1,h⟩)

theorem unchanged (x : Row) (b c : Bool)
    (u : step (branch x b c 1) 3=b) (v : step (branch x b c 19) 3=c) :
    branch x b c=run x := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,←ih]
    funext i
    by_cases e : i≠3
    · exact clean _ _ _ _ _ (Or.inl e)
    have : i=3 := by omega
    subst i
    by_cases w : t=1
    · subst t
      exact u.symm
    by_cases z : t=19
    · subst t
      exact v.symm
    exact clean _ _ _ _ _ (Or.inr (by omega))

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Loop
