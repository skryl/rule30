import Rule30.GridRevisitClockRailAlarm
import Rule30.GridRevisitClockRailPairRead

/-! A literal vertical pattern 01101101. Low-order bit first.
The same eight samples at an aligned port work at both speeds. -/
namespace Rule30.Grid.Revisit.ClockRail.Eight
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000

variable {s n d i k t r q : Nat} {y : Row} {b : Bool}
set_option exponentiation.threshold 1500

def word (t : Nat) := (182:Nat).testBit t
def hit (y : Row) (p : Int) (t : Nat) :=
  ∀u : Nat,u<8 → Rule30.run y (t+u) p=word u
def rings (y : Row) (p : Int) := ∃t,hit y p t

theorem samples (b : Bool) : ∀j : Fin 7,
    (Repeat.manyBits ((Turn.lead b).take (j.val+1)).reverse minusBits).testBit j.val=
      word (j.val+1) := by cases b <;> decide +kernel

theorem after {x : Tape} (h : Post x n i b) (k u : Nat) (l : u<7) :
    steps x (date i b k+(u+1)) (n+713*k+u)=word (u+1) := by
  let m := n+713*k
  let z := steps x (date i b k)
  have w : ∀j<713,drop z m j=minusBits.testBit j := by
    intro j g
    have y := h.word (k:=k) (Nat.le_refl _) j g
    rw [←phase,show date i b k%15=0 by rw [show_date];omega] at y
    exact y
  have a : Future z m (Turn.lead b) := by
    unfold z m;rw [show_date]
    exact (h.later k).2.1.mark
  have p : Future z m ((Turn.lead b).take (u+1) ++ (Turn.lead b).drop (u+1)) := by
    rwa [List.take_append_drop]
  have g := (Trigger.split p).1
  rw [Future,List.length_take,show (Turn.lead b).length=9 by cases b <;> rfl,
    Nat.min_eq_left (by omega)] at g
  rw [steps_add]
  change drop (steps z (u+1)) m u=_
  rw [Repeat.before,g,Counter.fillLocalMany w _ u (by omega),Repeat.many_ok]
  exact samples b ⟨u,l⟩

theorem aligned (h : Launch y s n d i b) (q : Nat)
    (e : s+d+date i b k+q+1=n+713*k) : hit y (-↑q) (d+date i b k) := by
  intro u l
  let j := 2*(d+date i b k+u)+1
  have a : steps (steps (snapshot y (s+j)) d) (date i b k+u)
      (j+n+713*k-1+u)=word u := by
    have z := h.openEast j
    cases u with
    | zero => exact z.low _
    | succ u =>
      rw [show j+n+713*k-1+(u+1)=j+n+713*k+u by unfold j;omega]
      exact after z k u (by omega)
  rw [←steps_add,←Nat.add_assoc d (date i b k) u,view _ _ _ _ (by unfold j;omega),
    show ↑(s+j:Nat)+↑(d+date i b k+u:Nat)-↑(j+n+713*k-1+u:Nat)= -↑q by unfold j;omega] at a
  exact a

theorem reception (h : Launch y s n d i b) (l : n≤s+d) :
    ∃q : Nat,q<218 ∧ rings y (-↑q) := by
  obtain ⟨v,a⟩ := Wide.placement s n d i b l
  exact ⟨_,v,_,aligned h _ a⟩

end Rule30.Grid.Revisit.ClockRail.Eight
