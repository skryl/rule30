import Rule30.DoubleRelayBobbinTrackLatchOrder
import Rule30.DoubleRelayBobbinTrackLatchWidth

/-! A receiver compares elapsed intervals. The scale and time origin
are unknown. The measured durations may vary independently within
a common multiplicative band. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open TrackClock (gap)
set_option Elab.async false
set_option maxRecDepth 8192

def Accurate (d : Nat) (x y : Nat → Nat) (r : Nat) :=
  ∃a b : Nat,0<a ∧ 0<b ∧ ∀i,b*gap x (r+i)≤a*y i ∧ a*y i≤d*(b*gap x (r+i))

theorem measured (d : Nat) (x : Nat → Nat) (r : Nat) (h : 1≤d) :
    Accurate d x (fun i => gap x (r+i)) r := by
  refine ⟨1,1,by decide,by decide,fun i => ⟨Nat.le_refl _,?_⟩⟩
  exact Nat.le_mul_of_pos_left _ h

def Drop (y : Nat → Nat) (i : Nat) := y (i+1)<y i
def Three (y : Nat → Nat) (i : Nat) := Drop y i ∧ Drop y (i+10) ∧ Drop y (i+20)

variable {P v : Word} {H : Prop} {launch : Bool} {r : Nat} {y : Nat → Nat}

theorem real (h : Emitter P v H) (q : Accurate 2 (Clock.trace P v launch) y r) (i : Nat)
    (d : Drop y i) : High (initial P v) (r+i) := by
  apply Classical.byContradiction
  intro z
  obtain ⟨a,b,u,w,e⟩ := q
  have g := Nat.mul_lt_mul_of_pos_left (low h launch (r+i) z) w
  rw [Nat.mul_left_comm b 2] at g
  have l := (e (i+1)).1
  rw [←Nat.add_assoc] at l
  have c := (e i).2
  have := Nat.mul_lt_mul_of_pos_left d u
  omega

theorem sound (h : Emitter P v H) (q : Accurate 2 (Clock.trace P v launch) y r)
    {i : Nat} (a : Three y i) : H := by
  apply h.explicit.mp
  refine ⟨r+i,real h q i a.1,?_,?_⟩
  · rw [Nat.add_assoc];exact real h q _ a.2.1
  rw [Nat.add_assoc];exact real h q _ a.2.2

theorem sample0 (P : Word) :
    2^41≤factor (seed P) ∧ factor (CTS.next (seed P))=3 := by
  change 2^41≤1+2^(3*8)*Queue.body [false,false,true,false,false,false,false,false,false,false,false,false] ∧ _
  exact ⟨by decide,rfl⟩

theorem sample10 (P : Word) :
    2^41≤factor (iterateSource CTS.next (seed P) 10) ∧
      factor (CTS.next (iterateSource CTS.next (seed P) 10))=3 := by
  have e := Weave.middleAt (machine P).compile (false,[false])
  rw [show 8*(false,[false]).2.length=8 by rfl] at e
  rw [seed,show 10=8+2 by rfl,Code.plus,e]
  change 2^41≤1+2^(3*10)*Queue.body [true,false,false,false,false,false,false,false] ∧ _
  exact ⟨by decide,rfl⟩

theorem sample20 (P : Word) :
    2^41≤factor (iterateSource CTS.next (seed P) 20) ∧
      factor (CTS.next (iterateSource CTS.next (seed P) 20))=3 := by
  rw [seed,half]
  change 2^41≤1+2^(3*8)*Queue.body [false,false,false,false,false,false,true,false,false,false,false,false] ∧ _
  exact ⟨by decide,rfl⟩

theorem exact34 (P : Word) :
    factor (iterateSource CTS.next (seed P) 34)=2513169809409 ∧
      factor (CTS.next (iterateSource CTS.next (seed P) 34))=3 := by
  have e := Weave.middleAt (machine P).compile (true,[false])
  rw [show 8*(true,[false]).2.length=8 by rfl] at e
  rw [seed,show 34=20+(8+6) by rfl,Code.plus,half,Bool.not_false,Code.plus,e]
  let x : CTS.Config (table P) := ⟨(4:Fin 8),suffix⟩
  let y : CTS.Config (table P) := ⟨(2:Fin 8),[true,false,false,false,false,false]⟩
  have f : iterateSource CTS.next x 6=y := by
    simp only [x,y,suffix,iterateSource,CTS.next,Bool.false_eq_true,if_false]
    congr 1
    apply Fin.ext
    change ((((((4+1)%8+1)%8+1)%8+1)%8+1)%8+1)%8=2
    decide
  change factor (iterateSource CTS.next x 6)=2513169809409 ∧
    factor (CTS.next (iterateSource CTS.next x 6))=3
  rw [f]
  let z := 1+2^(3*6)*Queue.body [true,false,false,false,false,false,false,false]
  change z=2513169809409 ∧ _
  exact ⟨by unfold z;decide,rfl⟩

theorem size34 (P : Word) :
    2^41≤factor (iterateSource CTS.next (seed P) 34) ∧
      factor (iterateSource CTS.next (seed P) 34)<2^42 ∧
      factor (CTS.next (iterateSource CTS.next (seed P) 34))=3 := by
  obtain ⟨f,g⟩ := exact34 P
  exact ⟨by omega,by omega,g⟩

theorem size (P : Word) (k : Nat) (l : k=0 ∨ k=10 ∨ k=20 ∨ k=34) :
    2^41≤factor (iterateSource CTS.next (seed P) k) ∧
      factor (iterateSource CTS.next (seed P) (k+1))=3 := by
  rw [iter_next]
  rcases l with rfl|rfl|rfl|rfl
  · exact sample0 P
  · exact sample10 P
  · exact sample20 P
  exact ⟨(size34 P).1,(size34 P).2.2⟩

theorem falls (h : Emitter P v H) (q : Accurate 2 (Clock.trace P v launch) y r)
    {i : Nat} (e : iterateSource CTS.next (initial P v) (r+i)=seed P)
    {k : Nat} (l : k=0 ∨ k=10 ∨ k=20 ∨ k=34) : Drop y (i+k) := by
  obtain ⟨a,b,u,w,f⟩ := q
  have m := (f (i+k)).1
  have n := (f (i+k+1)).2
  obtain ⟨p,s⟩ := size P k l
  rw [duration h,←Nat.add_assoc r,Code.plus,e,←Nat.mul_assoc] at m
  rw [duration h,←Nat.add_assoc r _ 1,←Nat.add_assoc r i,scaled,Nat.add_assoc (r+i),Code.plus,e,s] at n
  have g := Nat.mul_le_mul_left (b*unit (table P) (r+i+k)) p
  have c := Nat.mul_pos w (positive (table P) (r+i+k))
  unfold Drop
  suffices g : a*y (i+k+1)<a*y (i+k) from Nat.lt_of_mul_lt_mul_left g
  rw [←Nat.mul_assoc b,←Nat.mul_assoc b] at n
  cases launch <;> simp only [extra,if_true,Bool.false_eq_true,if_false,
    Nat.add_zero,Nat.mul_add] at m n <;> omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order
