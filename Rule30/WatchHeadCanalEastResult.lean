import Rule30.WatchHeadCanalEastSearch

/-! A direct lower bound on the western offset needed for a
generated marked head. A separate reduction permits any receiver
whose verdict is sensitive to a change at or above the marked tap. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East
open Fast (Clock)
open Compass.Pulse (Word)

variable {e : Encoding} {c : Clock} {w v : Word} {p : Plan.Target} {k u d : Nat} {r : Int}

theorem high (a : Bool) (v : Word) : 4*2^(3*v.length)≤body (a::v) := by
  induction v generalizing a with
  | nil => rw [body];simp;omega
  | cons b v ih =>
    rw [body,List.length_cons,Nat.mul_succ,Nat.pow_add,show 2^3=8 by decide]
    have := ih b
    omega

theorem scale (a : c.x=e.row w) (f : c.E=launch 0 w)
    (g : Age.Run p.prog c 0 k u)
    (b : Age.current p.prog w k=true::v) (l : position c (3*k) u≤r+↑d) :
    3*2^(3*(k+v.length))≤radius e w r d+launch 0 w := by
  have z := launchAt g f
  rw [b] at z
  have t : 3*2^(3*v.length)≤body (true::v)-3 := by
    have h := high true v
    cases v with
    | nil => decide
    | cons x v =>
      rw [List.length_cons,Nat.mul_succ,Nat.pow_add,show 2^3=8 by decide] at h ⊢
      have := Nat.two_pow_pos (3*v.length)
      omega
  have q := (clock e a).balance z (by rw [body];omega)
  have h := Nat.mul_le_mul_left (c.P*2^(3*k)) t
  rw [show c.P*2^(3*k)*(3*2^(3*v.length))=c.P*(3*2^(3*(k+v.length))) by
    rw [Nat.mul_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm (2^(3*k))]] at h
  have o := Nat.le_mul_of_pos_left (radius e w r d) c.positive
  rw [←f]
  apply Nat.le_of_mul_le_mul_left _ c.positive
  rw [Nat.mul_add c.P (radius e w r d) c.E]
  unfold radius at *
  omega

theorem generated (a : c.x=e.row w) (f : c.E=launch 0 w)
    (g : Age.Run p.prog c 0 k u) (m : c.Mark p.prog.size p.mark.val (c.row u))
    (h : w.length≤k) (l : position c (3*k) u≤r+↑d) :
    2*2^(3*k)≤radius e w r d := by
  have b : (Age.current p.prog w k).head?=some true :=
    ((c.mark (p:=p) (g.endState (c.start f))).mpr m).2
  obtain ⟨v,z⟩ : ∃ v, Age.current p.prog w k=true::v := by
    cases t : Age.current p.prog w k with
    | nil => rw [t] at b;contradiction
    | cons x v =>
      rw [t] at b
      exact ⟨v,congrArg (fun i => i::v) (Option.some.inj b)⟩
  have t := scale (p:=p) a f g z l
  have q := (Queue.range 0 w).2
  have o := Nat.pow_le_pow_right (by decide : 0<2)
    (show Queue.limit 0 w≤3*k by unfold Queue.limit;omega)
  have y := Nat.pow_le_pow_right (by decide : 0<2)
    (show 3*k≤3*(k+v.length) by omega)
  omega

def timely (e : Encoding) (p : Plan.Target) (r : Int) (d : Word → Nat) :=
  ∀ w, Halts CTS.next p.marked (CTS.initial p.prog w) →
    ∃ (c : Clock) (k u t : Nat), c.x=e.row w ∧ c.E=launch 0 w ∧
      Age.Run p.prog c 0 k u ∧ c.Mark p.prog.size p.mark.val (c.row u) ∧
      t≤d w+c.P*u/3 ∧ Responds (run c.x (c.P*u)) (position c (3*k) u) r t

theorem bounded {d : Word → Nat} (h : timely e p r d) (w : Word) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔ search e w r (d w) p=true := by
  apply reduction
  intro g
  obtain ⟨x,i,t,b,a,f,z,m,l,y⟩ := h w g
  exact ⟨x,i,t,a,f,z,m,by have := y.reach;omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East
