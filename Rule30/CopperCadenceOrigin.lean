import Rule30.CopperCadenceDeck

/-! The control word is an odd number of dyadic strides above the singleton. The two contact rows differ only at the selected moving head. -/
namespace Rule30.Copper.Cadence
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (K wait seedTape extra delta)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

def odd (z : Word) := 1+body (script z)

theorem residue (z : Word) : odd z%2=1 := by
  have s : script z=true::(script z).tail := rfl
  unfold odd
  rw [s,body,Bool.toNat_true]
  omega

theorem shift (n : Nat) (z : Word) :
    age 0 (request n z)=age 0 seedTape+2^(K n+1)*odd z := by
  have h : age 0 (extra n++script z)=age 0 (extra n)+2^(K n+1)*body (script z) := by
    rw [age,age,Queue.Binary.appended,Chant.long,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,
      Nat.one_mul,Nat.mul_add,Nat.mul_comm (2^K n) 2,Nat.mul_assoc]
    omega
  rw [request,h,Chant.gap,odd,Nat.mul_add,Nat.mul_one,Nat.add_assoc]

theorem above {q : Socket} {u v : Word} {r : Nat}
    (e : age 0 v=age 0 u+2^(q.command+1)*r) (h : r%2=1) :
    Rightmost (Chant.seed q v) (Chant.seed q u) q.ray := by
  constructor
  · rw [Chant.rail _ _ _ (Int.le_refl _),Chant.rail _ _ _ (Int.le_refl _),
      Socket.original,Socket.original,Socket.entry,Socket.entry,e,←Nat.add_assoc,Socket.ray,
      q.clock.stride,decide_eq_true h,Bool.xor_true]
    intro a
    exact (Bool.not_eq_self _).mp a
  intro i l
  rw [Chant.rail _ _ _ (Int.le_of_lt l),Chant.rail _ _ _ (Int.le_of_lt l),
    Socket.original,Socket.original,Socket.entry,Socket.entry,e,←Nat.add_assoc]
  exact q.clock.periodic _ _ r i l

theorem swap {q : Socket} {u v : Word}
    (a : Rightmost (Chant.seed q v) (Chant.seed q u) q.ray) :
    Copper.flip (run (Chant.board q u) q.tick) (Chant.port q)=
      run (Chant.board q v) q.tick := by
  have z := Ruler.front a q.tick
  funext i
  rw [Copper.flip]
  let j := Chant.base q+i-↑q.tick
  have f (w : Word) : run (Chant.board q w) q.tick i=frame (Chant.seed q w) q.tick j := by
    rw [Chant.board,translate,frame,show j+↑q.tick=Chant.base q+i by unfold j;omega]
  have d := Chant.pos q
  unfold Chant.stationAt at d
  rw [f,f]
  split
  · rename_i h
    rw [show j=q.ray by unfold j;omega]
    exact (Bool.eq_not_of_ne z.1).symm
  rename_i h
  by_cases l : j<q.ray
  · rw [Chant.below _ _ _ l,Chant.below _ _ _ l]
  exact (z.2 _ (by unfold j at *;omega)).symm

variable (P : Word) (n : Nat) (z : Word)

theorem raised :
    let q := rig P n z
    Rightmost (Chant.seed q (request n z)) (Chant.seed q seedTape) q.ray :=
  above (q:=rig P n z) (shift n z) (residue z)

theorem exchange :
    let q := rig P n z
    Copper.flip (run (row P n z true) q.tick) (Chant.port q)=run (row P n z false) q.tick :=
  swap (raised P n z)

end Rule30.Copper.Cadence
