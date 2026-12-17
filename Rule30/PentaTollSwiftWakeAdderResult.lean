import Rule30.PentaTollSwiftWakeAdderAlarm

/-!
Every nominal input runs the same recurring physical half-adder and
has the bank of unbounded clocks. The first alarm is the arithmetic
answer encoded by a delay of zero, one or two ticks. It is a finite
arithmetic task. No source-machine halt equivalence is asserted.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
open Carrier
set_option Elab.async false
set_option maxHeartbeats 2100000

/-- A turn, in ordinary coordinates. Site r receives the control and
the sum first appears in complemented form at its eastern neighbor. -/
def Turn (x : Nat → Row) (t : Nat) (r : Int) (b c : Bool) :=
  let s := b ^^ c
  x (t-10) (r+12)=c ∧ x t (r-21)=b ∧
  x t r=b ∧ x t (r+1)=false ∧ x t (r+2)=(!c) ∧
  x (t+1) (r+1)=(!s) ∧ x (t+2) (r+1)=true ∧ x (t+2) (r+2)=s ∧
  x (t+2) (r+3)=(!c) ∧ x (t+3) (r+1)=s ∧ x (t+3) (r+2)=(b && c)

theorem moving (n : Nat) (b c : Bool) (t : Nat) (j : Int) :
    run (board n b c) t j=ray (input b c) t (j+↑t-↑(offset n)) := by
  rw [board,shift,ray,show j+↑t-↑(offset n)-↑t=j-↑(offset n) by omega]

theorem turn (n : Nat) (b c : Bool) (k : Nat) :
    let t := originTime k
    Turn (run (board n b c)) t (↑(offset n)+112-↑t) b c := by
  have t : 620≤originTime k := Nat.le_add_right _ _
  have l : 610<originTime k-1 := by omega
  have h := gate b c false false k _ l (by omega)
  have p : path b c (trial (originTime k-1) (originTime k) false false)=ray (input b c) :=
    funext (plain b c _ rfl rfl)
  dsimp only at h ⊢
  rw [p] at h
  obtain ⟨u,v,z,g,_,w,e,q,f,a,j,_⟩ := h
  have d := (positions b c k).2.1
  simp only [Bool.xor_false] at u v z g w e q f a j
  unfold Turn
  dsimp only
  repeat rw [moving]
  have atSite {x : Row} {i r : Int} {y : Bool} (xv : x i=y) (l : r=i) : x r=y := by rwa [l]
  exact ⟨atSite d (by omega),atSite u (by omega),atSite v (by omega),atSite z (by omega),
    atSite g (by omega),atSite w (by omega),atSite e (by omega),atSite q (by omega),
    atSite f (by omega),atSite a (by omega),atSite j (by omega)⟩

theorem fixed (n : Nat) (b c : Bool) :
    Turn (run (board n b c)) (start n) 0 b c := by
  have g := turn n b c (7+2*n)
  dsimp only at g
  rwa [show (↑(offset n):Int)+112-↑(originTime (7+2*n))=0 by unfold offset originTime;omega] at g

theorem result (n : Nat) (b c : Bool) :
    Nonempty (Ring.Bank (input b c) (clock 16 20)) ∧
    (∀ k,Turn (run (board n b c)) (originTime k) (↑(offset n)+112-↑(originTime k)) b c) ∧
    Turn (run (board n b c)) (start n) 0 b c ∧
    Answer (run (board n b c)) (date n) b c :=
  ⟨bank b c,turn n b c,fixed n b c,halfAdder n b c⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
