import Rule30.HiddenFollowPhaseBridgeCheck

/-!
Arrival includes the complete earlier clock, so a fresh tape
below the bridge can be used on the very same orbit. This
interface also composes with arbitrary lists of commands.
-/
namespace Rule30.HiddenFollow.Phase.Bridge
open HiddenTile HiddenTile.Relay
open Loop.Refire (East)
open Ruler (frame)

def Arrival (x : Row) (j : Int) (p : Nat) (s : State) (t : Nat) : Prop :=
  (∀ r<t, Border (frame x r) j (p+r)) ∧ s.On (frame x t) j ∧ (p+t)%34=s.phase%34

variable {x : Row} {j : Int} {q p t : Nat} {s : State}
variable {a b c : Bool} {v : List Bool}

theorem verified (h : East x j q) (g : check s t p q=true) :
    Arrival x j p s t := by
  induction t generalizing x p q with
  | zero =>
    rw [check,decide_eq_true_eq] at g
    rw [Arrival,Ruler.origin]
    refine ⟨fun r l => by omega,?_,g.2⟩
    have y := h.strip s.width
    rw [g.1] at y
    exact y
  | succ t ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨u,w,e⟩ := ih (x:=frame x 1) (p:=p+1) (q:=tick q) (h.track 1) g.2
    rw [←Ruler.add,Nat.add_comm 1 t] at w
    refine ⟨?_,w,by omega⟩
    intro r l
    cases r with
    | zero => rw [Ruler.origin]; exact ⟨q,fun i _ => h i,g.1⟩
    | succ r =>
      have d := u r (by omega)
      rwa [←Ruler.add,Nat.add_comm 1 r,show p+1+r=p+(r+1) by omega] at d

theorem cycle (s : State) (v : List Bool) :
    (s.phase+13*v.length+elapsed s v)%34=(finish s v).phase%34 := by
  induction v generalizing s with
  | nil => simp [elapsed,finish]
  | cons b v ih =>
    rw [List.length_cons,elapsed,finish,←ih]
    have := s.cycle b
    omega

theorem Arrival.go (h : Arrival x j p s t) (r : Cold x j p v) :
    Arrival x (j-↑(distance v)) (p+13*v.length) (finish s v) (t+elapsed s v) := by
  have k : Cold x j p (v++[]) := by simpa
  have f := (k.wait h.1).rephase h.2.2
  obtain ⟨z,_,u⟩ := travel h.2.1 f
  rw [←Ruler.add] at z
  refine ⟨?_,z,?_⟩
  · intro i l
    by_cases a : i<t
    · have e := k.wait (t:=i) (fun n d => h.1 n (by omega))
      exact (e.bottom (h.1 i a)).rephase (by omega)
    have e := u (i-t) (by omega)
    rw [←Ruler.add,show t+(i-t)=i by omega] at e
    exact e.rephase (by have := h.2.2;omega)
  have := h.2.2
  rw [←cycle]
  omega

set_option exponentiation.threshold 1400 in
theorem upper (h : East x (-1737) (word a b c)) :
    East x (-544) (Loop.Refire.Station.packet a b c) := by
  intro k
  rw [show (-544:Int)+↑k= -1737+↑(k+1193:Nat) by omega,h,word,
    Nat.testBit_two_pow_mul_add _ fit,if_neg (by omega),Nat.add_sub_cancel]

theorem launch (h : East x (-1737) (word a b c)) :
    let e := (a || b) && c
    Arrival x (-1737) 3 (enter e) (1409+12*e.toNat) :=
  verified h (actual a b c)

theorem assign (h : East x (-1737) (word a b c)) (d : Bool) :
    let e := d && c
    Arrival (put (run x 155) 0 d) (-1582) 158 (enter e) (1254+12*e.toNat) :=
  verified (h.intervene 155 1582 d (by decide)) (trial a b c d)

end Rule30.HiddenFollow.Phase.Bridge
