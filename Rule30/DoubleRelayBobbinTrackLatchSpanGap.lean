import Rule30.DoubleRelayBobbinTrackLatchSpanMass

/-! A coincidence modulo seven of two successive Walker highs
identifies a ten-command gap of the original source. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Span
open HiddenTile.Ivy.Fifo (Word line tick cursor takeOne)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable {P v : Word} {H : Prop} {i j : Nat}

theorem step (t : Bell.Tuned P) (h : Emitter P v H) (i : Nat) :
    let x := High (CTS.initial (program P) (tape v)) i
    let a := Queue.body (expanded P v i)
    let b := Queue.body (expanded P v (i+1))
    (x → b%7=(a+1+weight (i%8))%7) ∧ (¬x → b%7=(a+3)%7) := by
  change ((expanded P v i).head?=some true → _ ) ∧
    ((expanded P v i).head?≠some true → _)
  obtain ⟨b,u,e⟩ := List.exists_cons_of_ne_nil (live h i)
  unfold expanded
  rw [tick,e,takeOne,Queue.body]
  cases b
  · constructor
    · intro u;simp at u
    intro _
    simp only [Bool.false_eq_true,if_false,Bool.toNat_false]
    omega
  refine ⟨fun _ => ?_,fun y => (y rfl).elim⟩
  simp only [if_true,Bool.toNat_true]
  rw [Queue.append,Nat.add_mod,Nat.mul_mod,TrackClock.eight,HiddenTile.Ivy.Fifo.table,mass t]
  omega

theorem gap (t : Bell.Tuned P) (h : Emitter P v H)
    (a : Bell.Adj (CTS.initial (program P) (tape v)) i j) :
    Queue.body (expanded P v j)%7=
      (Queue.body (expanded P v i)+1+weight (i%8)+3*(j-i-1))%7 := by
  obtain ⟨u,y,l,f⟩ := a
  obtain ⟨n,rfl⟩ : ∃n,j=i+(n+1) := ⟨j-i-1,by omega⟩
  clear l y
  induction n with
  | zero =>
    rw [show i+(0+1)-i-1=0 by omega,Nat.mul_zero,Nat.add_zero]
    exact (step t h i).1 u
  | succ n ih =>
    specialize ih (fun k a b => f k a (by omega))
    have z := (step t h (i+(n+1))).2 (f _ (by omega) (by omega))
    rw [←Nat.add_assoc i (n+1)]
    omega

def tone (p d : Nat) := (1+weight p+3*(d+extra p true-1))%7

theorem jump (t : Bell.Tuned P) (h : Emitter P v H) (a : Bell.Adj (initial P v) i j) :
    Queue.body (expanded P v (rank P v j))%7=
      (Queue.body (expanded P v (rank P v i))+tone (i%8) (j-i))%7 := by
  have b : extra i true=extra (i%8) true := by
    unfold extra
    rw [show i%8%4=i%4 by omega]
  rw [gap t h (adjacent h a),rank_mod,next_gap a,b,tone,Nat.add_mod_mod]
  congr 1
  omega

theorem coincidence (t : Bell.Tuned P) (h : Emitter P v H) (a : Bell.Adj (initial P v) i j)
    (lit : Bool) (d : Nat) :
    arrival P v lit d (rank P v i)%7=arrival P v lit d (rank P v j)%7 ↔
      tone (i%8) (j-i)=0 := by
  rw [date t h,date t h]
  have y := jump t h a
  have z : tone (i%8) (j-i)<7 := Nat.mod_lt _ (by decide)
  cases lit <;> simp only [factor,Bool.false_eq_true,if_false,if_true] <;> omega

set_option synthInstance.maxSize 4096 in
private theorem widths : ∀p : Fin 8,∀n : Fin 9,
    Bell.valid p.val (n.val+6) → tone p.val (n.val+6)=0 → n.val+6=10 := by
  simp only [Bell.valid]
  decide +kernel

theorem ten (t : Bell.Tuned P) (h : Emitter P v H) (a : Bell.Adj (initial P v) i j)
    {lit : Bool} {d : Nat}
    (g : arrival P v lit d (rank P v i)%7=arrival P v lit d (rank P v j)%7) : j=i+10 := by
  have u := Bell.legal h a
  have l := u.1
  have r := u.2.1
  have e := widths ⟨i%8,by omega⟩ ⟨j-i-6,by omega⟩
  dsimp only at e
  rw [show j-i-6+6=j-i by omega] at e
  have := e u ((coincidence t h a lit d).mp g)
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Span
