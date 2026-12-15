import Rule30.CompassBellCrestTempoFieldCarryArcoPair

/-! Both single-tap diagnostics preserve every launch and every movement of the same local reader. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
open Pulse (Word)
open Recur
open Choral
open Rule30.HiddenTile
open Fir (view)
open Ruler (frame)
open Trill (Shape head moveAt)


def Ready (r : Nat → Row) := ∀k t,t<30 → Flags r k t
def earlyBit (e f : Bool) (t i : Nat) := (sweep (line e f) t).bits.testBit (63-t-i)

variable {x : Row} {s e f : Bool} {t : Nat}

theorem ready (h : Stable x s) : Ready (run x) :=
  fun k t l => (regular h k t).flags l

theorem prepare (h : Stable x s) : Shape x s := by
  simpa [Shape,face,view,run] using h 0

theorem firstRead (h : Stable x false) (e f : Bool) :
    PairAt (trace x e f) 0 0 true true := by
  have p := (pairs h 0 (j:=0) (by decide))
  have q := operands (prepare h) e
  exact ⟨p.1,p.2.1,by simpa [camera,view,delay,trace] using q.2.1,
    by simpa [camera,view,delay,trace,report] using q.2.2⟩

set_option maxHeartbeats 2000000 in
theorem noSignal (e f : Bool) : ∀t : Fin 9,
    code (earlyBit e f t.val)=0 ∧ Trill.moveBit (earlyBit e f t.val)=false := by
  cases e <;> cases f <;> decide +kernel

theorem initial (h : Stable x false) (e f : Bool) (l : t<9) :
    header (run (post x e f) t)=0 ∧ moveAt (run (post x e f) t)=false := by
  have b : 65-t<(sweep (line e f) t).size := width e f ⟨t,by omega⟩
  have p (j : Nat) (q : j≤8) : run (post x e f) t (-↑j)=earlyBit e f t j := by
    have w := (steps (prepare h) e f (t:=t) (by omega)).1 (63-t-j) (by omega)
    rw [show (-63:Int)+↑t+↑(63-t-j:Nat)= -↑j by omega] at w
    exact w
  unfold header code Trill.moveAt Trill.moveBit
  dsimp only
  rw [p 0 (by decide),p 1 (by decide),p 2 (by decide),p 3 (by decide),p 5 (by decide),
    p 6 (by decide),p 8 (by decide)]
  exact noSignal e f ⟨t,l⟩

theorem preserved (h : Stable x false) (g : e≠f) : Ready (trace x e f) := by
  intro k t l
  by_cases a : 10≤30*k+t
  · exact (edited h g a).flags l
  have b : k=0 := by omega
  subst k
  cases t with
  | zero => exact ready h 0 0 (by decide)
  | succ t =>
    have b : which (t+1)=0 := by unfold which;split <;> first | omega | split <;> first | omega | split <;> omega
    rw [Flags,b,decide_eq_false (show ¬t+1=27 by omega)]
    have p : camera (trace x e f) 0 (t+1)=trace x e f (t+1) := by
      funext i
      simp [camera,view]
    rw [p]
    cases t with
    | zero => exact initial h e false (t:=0) (by decide)
    | succ t => exact initial h e f (t:=t+1) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
