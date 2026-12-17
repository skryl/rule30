import Rule30.PentaTollSwiftBootSoloRippleFIFO

/-! The same raw digit stream can be read as a complemented binary
counter. Each successful ordinary increment then decrements this
second interpretation. A fixed site-3 contact signals exactly when
a whole complemented word had value zero. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def remaining : List Bool → Nat
  | [] => 0
  | b::bs => (!b).toNat+2*remaining bs

theorem sum (w : List Bool) : value w+remaining w+1=2^w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    rw [value,remaining,List.length_cons,Nat.pow_succ,←ih]
    cases b <;> simp <;> omega

theorem steady (w : List Bool) : add false w=w := by
  induction w with
  | nil => rfl
  | cons b bs ih => rw [add,Bool.false_and,ih];simp

theorem debit (w : List Bool) (e : 0<remaining w) :
    (add true w).length=w.length ∧ remaining (add true w)+1=remaining w := by
  induction w with
  | nil => simp [remaining] at e
  | cons b bs ih =>
    cases b with
    | false =>
      rw [add,Bool.and_false,steady]
      simp [remaining]
      omega
    | true =>
      have l : 0<remaining bs := by simp [remaining] at e;omega
      obtain ⟨r,f⟩ := ih l
      simp [add,remaining,r]
      omega

theorem grows (w : List Bool) (e : remaining w=0) :
    (add true w).length=w.length+1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => simp [remaining] at e
    | true =>
      have z : remaining bs=0 := by simp [remaining] at e;omega
      simp [add,ih z]

def lamp (x : Row) (i : Nat) := overflow (state x i)

theorem when (x : Row) (i : Nat) :
    lamp x i=run x (139074*i+69541) 3 := by
  rw [lamp,overflow,state,←run_add,←run_add,show 139074*i+69537+4=139074*i+69541 by omega]

variable {x : Row} {w rest : List Bool}

theorem ending (h : Active x) (e : w≠[]) (v : Valid x (code w++rest) w.length)
    (i : Nat) (l : i<w.length) :
    lamp x i=true ↔ i+1=w.length ∧ x 5=true ∧ remaining w=0 := by
  induction w generalizing x rest i with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨d,f,t⟩ := digit b bs bs.length v
    obtain ⟨a,q,r⟩ := status h
    rw [d,f] at q r
    cases i with
    | zero =>
      rw [lamp,first,r]
      cases bs with
      | nil => cases b <;> simp [remaining]
      | cons u us => simp
    | succ i =>
      have z : bs≠[] := by intro c;rw [c] at l;simp at l
      have m := ih a z t i (by simpa using l)
      rw [lamp,advance]
      unfold lamp at m
      rw [m,q,List.length_cons,remaining]
      have g : bs.isEmpty=false := by cases bs <;> simp_all only [ne_eq,not_true_eq_false,List.isEmpty_cons]
      rw [g]
      cases b <;> simp <;> omega

theorem silent (h : Active x) (v : Valid x (code w++rest) w.length)
    (e : 0<remaining w) (i : Nat) (l : i<w.length) : lamp x i=false := by
  have g : w≠[] := by intro g;rw [g,remaining] at e;omega
  apply Bool.eq_false_iff.mpr
  intro p
  exact Nat.ne_of_gt e ((ending h g v i l).mp p).2.2

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
