import Rule30.QueueDialUnisonResult

/-! Why vary the period? With a common start and a common
stride, distinct equal-width inputs cannot share even one
command date after consumption. Two dates can always be made
to agree using odd dilations and initial offsets. This section
is arithmetic for any Binary program, without a sender claim. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Unison
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Collision (machine input now late price strobe tail q Wire sample)
set_option maxRecDepth 4096

open Flare.Focus.Path (live)
open Binary (body)

private theorem ageBound {x y v w : Word} {k t : Nat}
    (e : x.length=y.length) (l : x.length≤k)
    (a : age 0 x+t=age k v) (g : age 0 y+t=age k w) :
    Binary.body w≤Binary.body v := by
  have p := (Binary.bounds x).1
  have q := (Binary.bounds y).2
  rw [←e,Nat.pow_succ] at q
  have u := Nat.pow_le_pow_right (by decide : 0<2) l
  apply Nat.le_of_not_lt
  intro z
  have m := Nat.mul_le_mul_left (2^k)
    (show 2*Binary.body v+5+2≤2*Binary.body w+5 by omega)
  rw [Nat.mul_add _ _ 2] at m
  simp only [age,Nat.pow_zero,Nat.one_mul] at a g
  omega

theorem exclusive {x y v w : Word} {k t : Nat}
    (e : x.length=y.length) (l : x.length≤k)
    (a : age 0 x+t=age k v) (g : age 0 y+t=age k w) : x=y ∧ v=w := by
  have h := Nat.le_antisymm (ageBound e.symm (by omega) g a) (ageBound e l a g)
  have z := Binary.injective _ _ h
  rw [z] at a
  simp only [age,Nat.pow_zero,Nat.one_mul] at a g
  exact ⟨Binary.injective _ _ (by omega),z⟩

theorem difference {p : CTS.Program} {c : Clock} {v : Word} {i j : Nat}
    (a : Binary.Loaded c p) (e : c.E=age 0 v)
    (h : live p v j) (l : i<j) :
    ∃d,d%2=1 ∧ Binary.elapsed p v i+2^i*d=Binary.elapsed p v j := by
  have r := Binary.earlier a e h l
  have x := (Binary.reaches (k:=i) e (p:=p) (fun k u => h k (by omega))).2.1
  have y := (Binary.reaches e h).2.1
  let m := 2*Binary.body (Flare.Focus.Path.state p v i).tape+5
  let n := 2^(j-(i+1))*(2*Binary.body (Flare.Focus.Path.state p v j).tape+5)
  have f : c.E+Binary.elapsed p v j=2^i*(2*n) := by
    rw [y,age,show 2^j=2^i*2*2^(j-(i+1)) by
      rw [←Nat.pow_succ,←Nat.pow_add,Nat.add_sub_of_le (by omega)],Nat.mul_assoc,Nat.mul_assoc]
  change c.E+Binary.elapsed p v i=2^i*m at x
  have s : m<2*n := by
    apply Nat.lt_of_not_ge
    intro k
    have := Nat.mul_le_mul_left (2^i) k
    omega
  refine ⟨2*n-m,by unfold m at *;omega,?_⟩
  have k : 2^i*m+2^i*(2*n-m)=2^i*(2*n) := by
    rw [←Nat.mul_add,Nat.add_sub_of_le (by omega)]
  omega

theorem simultaneous {p : CTS.Program} {c d : Clock} {v w : Word} {i j : Nat}
    (a : Binary.Loaded c p) (e : c.E=age 0 v)
    (b : Binary.Loaded d p) (f : d.E=age 0 w)
    (h : live p v j) (g : live p w j) (l : i<j) :
    ∃s t x y : Nat,s%2=1 ∧ t%2=1 ∧
      x+s*Binary.elapsed p v i=y+t*Binary.elapsed p w i ∧
      x+s*Binary.elapsed p v j=y+t*Binary.elapsed p w j := by
  obtain ⟨t,r,k⟩ := difference a e h l
  obtain ⟨s,u,m⟩ := difference b f g l
  refine ⟨s,t,t*Binary.elapsed p w i,s*Binary.elapsed p v i,u,r,Nat.add_comm ..,?_⟩
  rw [←k,←m,Nat.mul_add s,Nat.mul_add t,←Nat.add_assoc,←Nat.add_assoc,
    Nat.add_comm (t*Binary.elapsed p w i),Nat.mul_left_comm s,Nat.mul_left_comm t,
    Nat.mul_comm s t]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Unison
