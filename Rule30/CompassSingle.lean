import Rule30.CompassPhase
import Rule30.CompassTapRun

/-!
A single variable cell, shared periodic tails and an active read at
an arbitrarily late time. For every lower bound, one of the next
twelve delays works for both inputs with every continuation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Palette
open Ruler
open Motion (Tape)
open Wake.Write (Command)

def row (w : Tape) (b : Bool) : Row := fun j =>
  if j<0 then w (-1-j).toNat else Phase.input b j

theorem ready (w : Tape) (b : Bool) : Ready 1 w (row w b) := by
  have a := Phase.front b
  refine ⟨⟨?_,a.2.1⟩,fun i => ?_⟩
  · intro j lo lt
    rw [row,if_neg (by omega)]
    exact a.early _ lt
  rw [row,if_pos (by omega),show (-1-(-1-(i:Int))).toNat=i by omega]

theorem control_independent (w : Tape) (b : Bool) :
    Compass.full false (row w b)=Phase.input b := by
  funext j
  rw [Compass.full,row]
  split
  · rw [Bool.false_and,Bool.xor_false,(Phase.front b).early j (by omega)]
  rfl

theorem sample_eq (w : Tape) (b : Bool) (n : Nat) :
    answer (row w b) n=(!Phase.sample b (22+n)) := by
  have e := (Cases.color_at (Phase.front b) (22+n)).1
  rw [answer,control_independent,←e,Phase.sample,show (197:Int)+↑(22+n:Nat)+5=
    202+↑(22+n:Nat) by omega]

theorem choose (m : Nat) :
    ∃ n, m≤n ∧ n<m+12 ∧ ∀ w b, answer (row w b) n=b := by
  obtain ⟨k,lo,hi,yes,no⟩ := Phase.polarity false (22+m)
  refine ⟨k-22,by omega,by omega,fun w b => ?_⟩
  rw [sample_eq,show 22+(k-22)=k by omega]
  cases b
  · rw [no];rfl
  rw [yes];rfl

def start (n : Nat) (o : Command) (w : Tape) (b : Bool) := row (prepare n o w) b

theorem read_late (m : Nat) :
    ∃ n, m≤n ∧ n<m+12 ∧ ∀ o w b,
      let x := start n o w b
      run x (224+10*n) (224+n)=(!b) ∧ run x (225+10*n) (223+n)=b ∧
      run x (1944+2020*n) 150=b ∧ run x (1945+2020*n) 149=o.result b ∧
      Ready (o.result b).toNat w (run x (2783+2020*n)) := by
  obtain ⟨n,lo,hi,r⟩ := choose m
  refine ⟨n,lo,hi,fun o w b => ?_⟩
  have h : ReadyAt n o w (start n o w b) := ready _ _
  have u := (Active.inputs (n:=n) h).2.2
  have v := h.gate
  have a := h.next
  have e : answer (start n o w b) n=b := r _ _
  rw [e,show tick n+4=224+10*n by unfold tick;omega,
    show tick n+5=225+10*n by unfold tick;omega,
    show site n+1=224+↑n by unfold site;omega] at u
  rw [e,show steps n-1=1944+2020*n by unfold steps;omega] at v
  rw [e] at a
  exact ⟨u.1,u.2,v.1,v.2,a⟩

def terminal (n i : Nat) := stock (duration n) (-1-i-duration n)
def fixed (n : Nat) (o : Command) := start n o (terminal n)

theorem bit (n : Nat) (o : Command) (b : Bool) : fixed n o b 202=b := rfl

theorem only (n : Nat) (o : Command) (j : Int) :
    fixed n o false j≠fixed n o true j ↔ j=202 := by
  rw [fixed,start,start,row,row]
  split
  · simp [show j≠202 by omega]
  exact Phase.pair _

theorem right (n : Nat) (o : Command) (b : Bool) (j : Int) (hi : 202<j) :
    fixed n o b j=stock 0 (j-14) := by
  rw [fixed,start,row,if_neg (by omega),Phase.input,if_neg (by omega),Phase.base,if_neg (by omega)]

theorem left (n : Nat) (o : Command) (b : Bool) (j : Int) (lo : j< -25*↑(duration n)) :
    fixed n o b j=stock 0 j := by
  have h : ReadyAt n o (terminal n) (fixed n o b) := ready _ _
  apply recover_left _ (duration n) (-↑(duration n)) _ _ (by omega)
  intro i lt
  have e := h.next.2 (-1-i-duration n).toNat
  rwa [terminal,show (-1:Int)-↑(-1-i-duration n).toNat=i+duration n by omega,
    Int.add_sub_cancel] at e

end Rule30.Rotor.Front.Pair.Compass.Port.Palette
