import Rule30.TwoFiveToffoli

/-! Place Toffoli among the adaptive arithmetic instructions. The
ordinary negative prefix is an exact concatenation of the next
tape, a 21-bit command and zeros. Every command uses the same
terminal time for either input, including changes of either literal. -/
namespace Rule30.Two.Feedback.Five.Toffoli
open Rotor.Front (shift)
open Routing.Op (Pins)
open Guarded (after)

def make (t : Nat) (a c : Bool) (y : Row) := shift (base a c y) (2*t)

def act (a c q : Bool) := a ^^ (q && !c)

structure Trace (x : Row) (t : Nat) (a c : Bool) : Prop where
  target : x (-(2*(t:Int)))=a
  condition : x (3-2*(t:Int))=c
  write : after x t (2*t) 0=act a c (x 0)
  guard : after x t (2*t) 1=true
  copy : after x t (2*t) 2=x 0
  retained : after x t (2*t) 3=c
  middle : after x t (2*t) 4=true
  returned : after x t (2*t) 8=x 0
  high : after x t (2*t) 9=true

variable {x y z : Row} {a c : Bool} {w t : Nat}

theorem load (h : Pins x (2*t+w) (make t a c y)) :
    Ready (shift x (-↑(2*t:Nat))) w t a c y := by
  intro j lo hi
  rw [shift,h _ (by omega) (by omega),make,shift,
    show j+ -↑(2*t:Nat)+2*(t:Int)=j by omega]

theorem fire (h : Pins x (2*t+w) (make t a c y)) (pos : 0<t) (d : period w ∣ t) :
    Trace x t a c ∧ Pins (after x t (2*t)) w y := by
  have r := load h
  have l := duration pos d
  have b := r.send pos d
  rw [Rotor.Front.move,← after,shift,show 2*(t:Int)+ -↑(2*t:Nat)=0 by omega] at b
  have raw (a c : Bool) : (code a c).testBit 0=a ∧ (code a c).testBit 3=c :=
    by decide +revert +kernel
  have u : x (-(2*(t:Int)))=a := by
    rw [show -(2*(t:Int))=0+ -↑(2*t:Nat) by omega]
    apply (r 0 (by omega) (by omega)).trans
    exact (raw a c).1
  have v : x (3-2*(t:Int))=c := by
    rw [show 3-2*(t:Int)=3+ -↑(2*t:Nat) by omega]
    apply (r 3 (by omega) (by omega)).trans
    exact (raw a c).2
  obtain ⟨p,x0,x1,x2,x3,x4,x8,x9⟩ := b
  exact ⟨⟨u,v,x0,x1,x2,x3,x4,x8,x9⟩,p⟩

theorem preserve (h : Pins y w z) :
    Pins (make t a c y) (2*t+w) (make t a c z) := by
  intro j lo hi
  rw [make,make,shift,shift,base,base]
  split
  · exact h _ (by omega) (by assumption)
  rfl

theorem base.edit (a c b d : Bool) (y : Row) (j : Int) :
    base a c y j≠base b d y j ↔ (j=0 ∧ a≠b) ∨ (j=3 ∧ c≠d) := by
  by_cases low : j<0
  · simp [base,low,show j≠0 by omega,show j≠3 by omega]
  rw [base,base,if_neg low,if_neg low]
  by_cases high : 21≤j
  · have top (a c : Bool) : (code a c).testBit j.toNat=false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (show code a c < 2^21 by decide +revert +kernel)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [top,show j≠0 by omega,show j≠3 by omega]
  have tab (a c b d : Bool) (k : Fin 21) :
      (code a c).testBit k.val≠(code b d).testBit k.val ↔
      (k.val=0 ∧ a≠b) ∨ (k.val=3 ∧ c≠d) := by decide +revert +kernel
  have p := tab a c b d ⟨j.toNat,by omega⟩
  dsimp only at p
  rwa [show (j.toNat=0)=(j=0) by apply propext;omega,
       show (j.toNat=3)=(j=3) by apply propext;omega] at p

theorem edit (t : Nat) (a c b d : Bool) (y : Row) (j : Int) :
    make t a c y j≠make t b d y j ↔
    (j= -(2*(t:Int)) ∧ a≠b) ∨ (j=3-2*(t:Int) ∧ c≠d) := by
  rw [make,make,shift,shift,base.edit,
    show (j+2*(t:Int)=0)=(j= -(2*(t:Int))) by apply propext;omega,
    show (j+2*(t:Int)=3)=(j=3-2*(t:Int)) by apply propext;omega]

def delay (w m : Nat) := period w*(m+1)
theorem delay.pos (w m : Nat) : 0<delay w m := Nat.mul_pos (period.pos _) (Nat.succ_pos _)

def card (a c : Bool) (m : Nat := 0) : Adaptive.Card where
  cells w := 2*delay w m
  ticks w _ := delay w m
  act := act a c
  make w := make (delay w m) a c
  observed w x := Trace x (delay w m) a c
  send := by
    intro w x y h _
    obtain ⟨e,l⟩ := fire h (delay.pos _ _) ⟨m+1,rfl⟩
    exact ⟨e,l,e.write,e.guard⟩

end Rule30.Two.Feedback.Five.Toffoli
