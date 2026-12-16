import Rule30.TrackLyricPace

/-! A literal input followed by optional finite working material.
The first high of an even site ends the 0b pairs. The clock 0001
ends the working material. All sites to its east are low. -/
namespace Rule30.TrackLyric.Sender
open Rotor.Front.Pair.Compass
open Queue (body)
open HiddenTile.Ivy.Fifo (Word line)
open TrackDuet (edge pad tape Stop Ongoing)
open TrackChorus (A)
set_option Elab.async false
set_option maxHeartbeats 550000

def cell (u y : Word) (i : Nat) :=
  if i<4 then false
  else if i≤4+2*u.length then pad u (i-4)
  else if i<5+2*u.length+y.length then y[i-(5+2*u.length)]?.getD false
  else decide (i=8+2*u.length+y.length)

def patch (u y : Word) :=
  List.ofFn fun i : Fin (9+2*u.length+y.length) => cell u y i.val

def East (x : Row) (u y : Word) :=
  ∀j : Int,8≤j → x j=(patch u y)[(j-8).toNat]?.getD false

def origin (n m : Nat) : Int := 13+2*n+m

variable {x : Row} {u y : Word} (h : East x u y)

include h in
theorem atSite (j : Int) (a : 8≤j) : x j=cell u y (j-8).toNat := by
  rw [h j a]
  by_cases b : (j-8).toNat<(patch u y).length
  · rw [List.getElem?_eq_getElem b]
    simp [patch]
  rw [List.getElem?_eq_none (Nat.le_of_not_lt b)]
  rw [patch,List.length_ofFn] at b
  rw [cell,if_neg (by omega),if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]
  rfl

include h in
theorem clock : Edge.Start x (origin u.length y.length) := by
  unfold Edge.Start origin
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [atSite h _ (by omega),cell,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),decide_eq_false (by omega)]
  · rw [atSite h _ (by omega),cell,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),decide_eq_false (by omega)]
  · rw [atSite h _ (by omega),cell,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),decide_eq_false (by omega)]
  · rw [atSite h _ (by omega),cell,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),decide_eq_true (by omega)]
  intro j l
  rw [atSite h _ (by omega),cell,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),decide_eq_false (by omega)]

include h in
theorem payload (i : Nat) (e : i≤2*u.length) : x (12+↑i)=pad u i := by
  rw [atSite h _ (by omega),cell,if_neg (by omega),if_pos (by omega),
    show (12+(↑i:Int)-8).toNat-4=i by omega]

include h in
theorem literal : tape x u.length=u ∧ Stop x u.length := by
  constructor
  · apply List.ext_getElem
    · simp [tape]
    intro i _ hi
    simp only [tape,List.getElem_ofFn]
    rw [show (↑(edge i):Int)+1=12+↑(2*i+1:Nat) by unfold edge;omega,
      payload h _ (by omega),pad,if_neg (by omega),if_neg (by omega),
      show (2*i+1)/2=i by omega,List.getElem?_eq_getElem hi];rfl
  refine ⟨Nat.zero_le _,?_,?_⟩
  · dsimp only
    rw [show (↑(edge u.length):Int)=12+↑(2*u.length:Nat) by unfold edge;omega,
      payload h _ (by omega),pad,if_pos rfl]
  intro i _ hi
  dsimp only
  rw [show (↑(edge i):Int)=12+↑(2*i:Nat) by unfold edge;omega,
    payload h _ (by omega),pad,if_neg (by omega),if_pos (by omega)]
  decide

def observedAge (P : CTS.Program) (x : Row) (n m : Nat) :=
  cursor P x (origin n m) (body (tape x n)+1)

def offer (P : CTS.Program) (x : Row) (n m k : Nat) :=
  target (observedAge P x n m k)+14*m

variable {P : CTS.Program} (q : Ongoing P u)

include q h in
theorem age (k : Nat) : observedAge P x u.length y.length k=A P u k := by
  rw [observedAge,(literal h).1,accurate q (clock h)]

include q h in
theorem head (k : Nat) :
    probe x (origin u.length y.length) (observedAge P x u.length y.length k)=
      ForwardLoom.Spur.heads P u k := by
  rw [age h q,fromAge q (clock h)]

include q h in
theorem accepted (k d : Nat) :
    (offer P x u.length y.length k+14*d)%14=5 ↔ (line P u k).length≤10 := by
  rw [offer,age h q,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,A,qualifies]

include q h in
theorem reach (k d : Nat) :
    let t := sampleAt (observedAge P x u.length y.length k)
    let j := origin u.length y.length+t
    let s := 524288*(offer P x u.length y.length k+14*d)
    t+(j-168).natAbs≤s+69108 ∧ t+(j-165).natAbs≤s+69116 := by
  have a := cone P u k
  dsimp only [TrackDuet.blockTime] at a
  dsimp only [offer,origin]
  rw [age h q]
  omega

end Rule30.TrackLyric.Sender
