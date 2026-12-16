import Rule30.TrackLyricWestTimer

/-! The first part of a slot reads B and selects one of two A dates.
A null pair advances by exactly one column. The receiver therefore
reaches the first nonzero column using only its single register. -/
namespace Rule30.TrackLyric.West.Slots
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1100

def legal (w : Word) (q : Nat) := ∃k v,q+(Queue.body w+1)=scale k v
def start (p : CTS.Program) (f : Nat → Bool) (q : Nat) (live : Bool) :=
  reach p f (exponent p q 0 (stage live))
def trace (p : CTS.Program) (w : Word) := signal p ((Queue.code p).row w)

variable {p : CTS.Program} {w v : Word} {f : Nat → Bool} {live a b : Bool}
  {q i j k n d e : Nat}

theorem clock (l : legal w q) (g : i<span p q) (x : d<8) :
    epoch p (appointment p (exponent p q i d))=exponent p q i d := by
  obtain ⟨k,v,h⟩ := l
  rw [atDate g x,scheduled p h]

theorem forward (l : legal w q) (r : legal w n) (g : i<span p q) (h : j<span p n)
    (x : d<8) (y : e<8) (z : exponent p q i d<exponent p n j e) :
    appointment p (exponent p q i d)<appointment p (exponent p n j e) := by
  apply later (p:=p)
  rw [clock l g x,clock r h y]
  exact z

theorem six (q i : Nat) (x : d<8) (p : CTS.Program) :
    exponent p q i d%8=d ∧ exponent p q i d/8=slot p q i := by unfold exponent;omega

theorem select (l : legal w q) (g : i<span p q)
    (r : reach p f (exponent p q i (stage live))) :
    reach p f (exponent p q i (second live (bBit p f q i live))) := by
  have x := rangeB live
  have z := (six q i x p).1
  apply jump r
  · rw [alarm,z]
    cases live <;> rfl
  · rw [atDate g x]
    change turn p _ (bBit p f q i live)=_
    unfold turn
    dsimp only
    rw [if_pos (show exponent p q i (stage live)%4=0 by cases live <;> simp only [exponent,stage,Bool.toNat_true,Bool.toNat_false] <;> omega)]
    unfold exponent second
    omega
  apply forward l l g g x (rangeA ..)
  unfold exponent second
  omega

theorem inspected (l : legal w q) (g : i<span p q)
    (r : reach p f (exponent p q i (stage live))) (h : pair p f q i live=(a,b)) :
    reach p f (exponent p q i (second live b)) ∧
    f (appointment p (exponent p q i (second live b)))=a := by
  have y : bBit p f q i live=b := congrArg Prod.snd h
  rw [←y,atDate g (rangeA ..)]
  exact ⟨select l g r,congrArg Prod.fst h⟩

theorem onward (l : legal w q) (g : i+1<span p q)
    (r : reach p f (exponent p q i (stage live))) (h : pair p f q i live=(false,false)) :
    reach p f (exponent p q (i+1) (stage live)) := by
  have u : i<span p q := by omega
  obtain ⟨a,e⟩ := inspected l u r h
  have z := (six q i (rangeA live false) p).1
  apply jump a
  · rw [alarm,e,Bool.and_false]
  · rw [e]
    unfold turn
    dsimp only
    have y : exponent p q i (second live false)%4=1 := by
      cases live <;> simp only [exponent,second,stage,Bool.toNat_true,Bool.toNat_false] <;> omega
    rw [y]
    simp only [Nat.one_ne_zero,if_false,Bool.false_eq_true,show ¬(1:Nat)=2 by decide]
    unfold exponent slot second
    simp only [Bool.toNat_false]
    omega
  apply forward l l u g (rangeA ..) (rangeB ..)
  unfold exponent slot second
  simp only [Bool.toNat_false]
  omega

theorem meet (h : q+(Queue.body w+1)=scale k v)
    (r : start p (trace p w) q live) :
    let c := TrackPairRead.code v.head?
    ∃i,i<span p q ∧ reach p (trace p w) (exponent p q i (second live c.2)) ∧
      trace p w (appointment p (exponent p q i (second live c.2)))=c.1 := by
  obtain ⟨i,a,b,c⟩ := stopColumn p h live
  have l : legal w q := ⟨k,v,h⟩
  have reachAt (j : Nat) (d : j≤i) : reach p (trace p w) (exponent p q j (stage live)) := by
    induction j with
    | zero => exact r
    | succ j ih =>
      exact onward l (Nat.lt_of_le_of_lt d a) (ih (by omega)) (c j d)
  exact ⟨i,a,inspected l a (reachAt i (Nat.le_refl _)) b⟩

end Rule30.TrackLyric.West.Slots
