import Rule30.QueueDialSeesawControl

/-! A common control half-line supports unlimited use. Its finite prefixes stabilize because each instruction pushes any variation in the remaining tape strictly west. -/
namespace Rule30.Penta.Dial.Seesaw
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}
open Packet Stride Plan.Packed


open Rotor.Front.Pulse (eventuallyRepeats half_period)

def Stable (f : Row → Row) :=
  ∀{x y : Row} {n : Nat},Pins x n y → Pins (f x) (n+1) (f y)

def recur (f : Row → Row) : Nat → Row → Row
  | 0,y => y
  | n+1,y => f (recur f n y)

def medium (f : Row → Row) : Row := fun i => recur f (-i).toNat (fun _ => false) i

theorem add (f : Row → Row) (n k : Nat) (z : Row) :
    recur f (n+k) z=recur f n (recur f k z) := by
  induction n with
  | zero => rw [Nat.zero_add,recur]
  | succ n ih => rw [Nat.succ_add,recur,recur,ih]

theorem margins {f : Row → Row} (h : Stable f) (n : Nat) :
    Pins (recur f n x) n (recur f n y) := by
  induction n with
  | zero => intro i l r; omega
  | succ n ih => exact h ih

theorem initial {f : Row → Row} (h : Stable f) (n : Nat) :
    Pins (medium f) n (recur f n (fun _ => false)) := by
  intro i l r
  let k := (-i).toNat
  rw [show n=k+(n-k) by unfold k;omega,add]
  exact margins h k _ (by unfold k;omega) r

theorem cyclic {f : Row → Row} (h : Stable f) : LeftEq (medium f) (f (medium f)) := by
  intro i l
  let n := (-i).toNat
  have p := initial h (n+1) i (by unfold n;omega) l
  have q := h (initial h n) i (by unfold n;omega) l
  exact p.trans q.symm

theorem stable (c : Bool) : Stable (load c) := by
  intro x y n p
  have f := Routing.Op.preserve firstSafe (Routing.Op.preserve secondSafe
    (Routing.Op.preserve thirdSafe (Five.Dwell.preserve (word c) p)))
  intro i l r
  refine f i ?_ r
  change -↑(20+(18+(19+(57*(word c).length+n))):Nat)≤i
  omega

theorem period {f : Row → Row} {k : Nat} {s t : Digit} (hk : 0<k) (h : Stable f)
    (op : ∀{r y : Row},Held r (f y) s → Held (stepBy r k) y t) :
    eventuallyRepeats (medium f) := by
  let z := Quint.put (medium f) s
  have q := Quint.placed (medium f) s
  have p : Held z (f (medium f)) s := ⟨q.base.trans (cyclic h),q.data⟩
  have r := (op p).base
  have e : eventuallyRepeats z := by
    apply half_period (39*k) 0 (57*k) (-57*↑k) (by omega)
    intro j l
    have w := r (j+↑(57*k:Nat)) (by omega)
    change run z (39*k) (j+↑(39*k:Nat))=run z 0 (j+↑(57*k:Nat)+↑(0:Nat))
    rw [run,Int.natCast_zero,Int.add_zero]
    change run z (13*(3*k)) (j+↑(57*k:Nat)-6*↑(3*k:Nat))=_ at w
    rw [show 13*(3*k)=39*k by omega,show j+↑(57*k:Nat)-6*↑(3*k:Nat)=j+↑(39*k:Nat) by omega] at w
    exact w.trans (q.base _ (by omega)).symm
  obtain ⟨d,p,hp,g⟩ := e
  refine ⟨min d 0,p,hp,fun i l => ?_⟩
  exact (q.base _ (by omega)).symm.trans ((g i (by omega)).trans (q.base _ (by omega)))

end Rule30.Penta.Dial.Seesaw
