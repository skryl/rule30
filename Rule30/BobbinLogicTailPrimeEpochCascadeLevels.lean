import Rule30.BobbinLogicTailPrimeEpochCascadeReturn

/-!
At every recurrence, the program and address return while the
operands and all higher cells keep evolving. For any finite payload
with a last high cell, growing prefixes of that very payload
distinguish every dyadic class of visit numbers, also at the two
intermediate outputs of each cascade.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Cascade
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable {s t : Tape} {d n : Nat}

theorem extended (h : Edge s d) (k : Nat) :
    ∃m≤d+48*2^k, Period s m (2^k) := by
  obtain ⟨j,_,p,f⟩ := periods s (d+48*2^k)
  by_cases l : k≤j
  · exact f _ l
  have e := h.walk (Twin.train clock.reverse [] (2^j))
  rw [Twin.train_len,List.length_nil,List.length_reverse,Nat.add_zero,
    show clock.length=24 by rfl,
    show 2*(24*2^j)=48*2^j by omega] at e
  have u := Nat.pow_le_pow_right (by decide : 0<2) (by omega : j+1≤k)
  rw [Nat.pow_succ] at u
  have pos : 0<2^j := Nat.pow_pos (by decide)
  have q := p.cycle (d+48*2^j) (by omega)
  rw [h.2 _ (by omega)] at q
  exact False.elim (Bool.noConfusion (e.1.symm.trans q))

private theorem trimmed (h : Same 29 s t) :
    Same (n-29) (drop s 29) (drop t 29) ↔ Same n s t := by
  constructor
  · intro e j l
    by_cases a : j<29
    · exact h _ a
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
    exact e i (by omega)
  intro e j l
  exact e (29+j) (by omega)

def payload (x : Row) (j : Nat) := drop (data x j) 29

private theorem edgeAt (i : Fin 4096) (a b : Bool) (e : Edge s d) :
    Edge (install programs i.val a b s) (29+d) := by
  have p (j : Nat) : install programs i.val a b s (29+j)=s j := by
    rw [install,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      show 29+j-29=j by omega]
  refine ⟨(p d).trans e.1,?_⟩
  intro j l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 29≤j)
  exact (p k).trans (e.2 _ (by omega))

theorem levels (i : Fin 4096) (a b : Bool) :
    ∃h≤29, ∀s : Tape,
      let x := row i.val a b s
      (∀j, PairLaw i.val (data x (2^h*j)) (data x (2^h*j+1)) (data x (2^h*j+2))) ∧
      ∀d, Edge s d → ∀k, ∃m≤d+48*2^(h+k), ∀t u v,
        Same m (payload x (2^h*u+t)) (payload x (2^h*v+t)) ↔ u%2^k=v%2^k := by
  obtain ⟨h,l,f⟩ := revisit i a b
  refine ⟨h,l,fun s => ⟨fun j => (f s j).2,?_⟩⟩
  intro d g k
  obtain ⟨n,p,u⟩ := extended (edgeAt i a b g) (h+k)
  refine ⟨n-29,by omega,fun t r v => ?_⟩
  have a0 := (f s r).1.trans (f s v).1.symm
  dsimp only [row] at *
  rw [launched,launched] at a0
  rw [payload,payload,launched,launched,Nat.add_comm (2^h*r),Nat.add_comm (2^h*v),
    compose t,compose t (2^h*v),trimmed (a0.later t),
    show Same n (age t (age (2^h*r) (install programs i.val a b s)))
      (age t (age (2^h*v) (install programs i.val a b s))) ↔
    Same n (age (2^h*r) (install programs i.val a b s))
      (age (2^h*v) (install programs i.val a b s)) from ⟨earlier,fun e => e.later t⟩,
    u.same,Nat.pow_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)),congrArg _⟩

end Field.Pair.Prime.Epoch.Half.Memory.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
