import Rule30.CopperGuardFieldSimulation

/-!
Even on positive inputs of the same width, which all deliver
a zero on the same ray at the same later time, the physical
launch date uniquely determines the entire supplied input.
-/
namespace Rule30.Copper.GuardField
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick)
open ForwardLoom.Bobbin (source X Y copies)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)
open GuardBobbin (Q zeros blocks five)

open GuardThread (Rail)

theorem unique (g : Bool → Word) (l : ∀ b c, (g b).length=(g c).length)
    (h : ∀ b c, g b=g c → b=c) {u v : Word} (p : u.length=v.length)
    (e : u.flatMap g=v.flatMap g) : u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at p
    | cons c v =>
      rw [List.flatMap_cons,List.flatMap_cons] at e
      exact congr (congrArg List.cons (h b c (List.append_inj_left e (l _ _))))
        (ih (Nat.succ.inj p) (List.append_inj_right e (l _ _)))

theorem repeated (n : Nat) (u v : Word) (l : u.length=v.length)
    (e : expand (n+1) u=expand (n+1) v) : u=v := by
  apply unique (List.replicate (n+1)) (by simp) _ l e
  intro b c h
  rw [List.replicate_succ,List.replicate_succ] at h
  exact (List.cons.inj h).1

variable {x y u v : Word} (lx : x.length=u.length) (ly : y.length=v.length)

include lx ly

theorem inside (t : Nat) (e : inner t x y=inner t u v) : x=u ∧ y=v := by
  have f : (low x y).length=(low u v).length := by
    rw [(direct _ _).1,(direct _ _).1,lx,ly]
  have g : (high x y).length=(high u v).length := by
    rw [(complement _ _).1,(complement _ _).1,lx,ly]
  have k : (blocks (low x y)++blocks (zeros (t+1))).length=
      (blocks (low u v)++blocks (zeros (t+1))).length := by
    rw [List.length_append,List.length_append,GuardBobbin.size,
      GuardBobbin.size (low u v),f]
  unfold inner at e
  have a1 := List.append_cancel_right (List.append_inj_left e k)
  have a2 := List.append_inj_right e k
  have p : low x y=low u v :=
    unique five (by decide) (by decide) f a1
  have q : high x y=high u v :=
    unique benign (by decide) (by decide) g a2
  rw [high,high,p,ly] at q
  rw [low,low,ly] at p
  exact ⟨repeated _ _ _ lx p,List.append_cancel_left (List.append_cancel_right q)⟩

theorem recovered (e : code x y=code u v) : x=u ∧ y=v := by
  rw [code,code,lx,ly,input,input,load,load] at e
  have h := List.append_cancel_right e
  have l : (records (a u.length v.length) (b u.length v.length) (r u.length v.length) x y).length=
      (records (a u.length v.length) (b u.length v.length) (r u.length v.length) u v).length := by
    rw [(extent ..).1,(extent ..).1,lx,ly]
  have q := unique ForwardLoom.Bobbin.Logic.bit (by decide) (by decide) l h
  rw [records,records] at q
  exact inside lx ly _ (List.append_cancel_left
    (List.append_cancel_right (List.append_cancel_right q)))

omit lx ly in
theorem sameStart (m i j a b t : Nat) (x : i+t=m*a) (y : j+t=m*b)
    (u : i<m) (v : j<m) : i=j := by
  have z : m*a<m*(b+1) := by rw [Nat.mul_succ];omega
  have w : m*b<m*(a+1) := by rw [Nat.mul_succ];omega
  have p : a=b := by
    have := Nat.lt_of_mul_lt_mul_left z
    have := Nat.lt_of_mul_lt_mul_left w
    omega
  rw [p] at x
  omega

omit lx ly in
theorem originSmall (x y : Word) :
    age 0 (code x y)<2^command x y := by
  apply Nat.lt_of_lt_of_le (GuardBobbin.upper 0 _)
  rw [length]
  exact Nat.pow_le_pow_right (by decide)
    (by unfold command R J base N sizeAt width;omega)

theorem distinct (e : issue x y=issue u v) : x=u ∧ y=v := by
  have p : command x y=command u v := by rw [command,command,lx,ly]
  have g : (rig x.length y.length).stride=(rig u.length v.length).stride := by rw [lx,ly]
  change (rig x.length y.length).stride*launch x y (command x y)=
    (rig u.length v.length).stride*launch u v (command u v) at e
  rw [g] at e
  have d := Nat.eq_of_mul_eq_mul_left (rig u.length v.length).positive e
  have z := absolute x y _ (liveHead x y)
  have w := absolute u v _ (liveHead u v)
  have l := originSmall x y
  rw [d,p] at z
  rw [p] at l
  have q := sameStart (2^command u v) _ _ (2*body (tape x y (command u v))+5)
    (2*body (tape u v (command u v))+5) _ z w l (originSmall u v)
  apply recovered lx ly
  apply Queue.Binary.injective
  rw [age,age,Nat.pow_zero,Nat.one_mul,Nat.one_mul] at q
  omega

end Rule30.Copper.GuardField
