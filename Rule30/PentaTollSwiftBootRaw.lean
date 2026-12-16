import Rule30.PentaTollSwiftBootShortFixed

/-! On the shorter installation, the single-register test is
equivalent to a site-220 equality on live groups alone. The
western program already suppresses every other pickup and every
lamp that would have needed to return to such a group. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Short
open Literal (Token)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {w : List Token}

theorem register (w : List Token) (k : Nat) :
    run (armed w) (417222*k) 4 =
      if listen k then run (armed w) (417222*k-344) 220 else false := by
  have b : length*n w+417222*k=length*(n w+3*k) := by unfold length;omega
  have a := align w
  rw [restart,←run_add,b,(loaded w).data,show (n w+3*k)/3=k+groups w by omega,
    menu,if_neg (by omega),groups,repeats,echo]
  cases t : listen k with
  | false => rfl
  | true =>
    have z := Boot.positive t
    rw [if_pos rfl,if_pos rfl,sample,if_neg (by omega),←run_add]
    change run _ _ _=_
    rw [show length*n w+(417222*k-344)=417222*(k+Nine.fixed.period/3*w.length)-344 by
      unfold length groups at *;omega]

theorem admitted (m : Initial w) (j : Nat) (b : receive cards (menu w) (board w) j=true) :
    Prune.accept j=true := by
  by_cases h : j<n w
  · rw [initial _ _ h] at b
    have c := Prune.first m ((Nine.fixed.seedBit_iff _ _).mp b)
    simpa only [Prune.accept,Reach.gate,n,Nat.add_mul_mod_self_left] using c
  have a := align w
  change (Nine.fixed.openAt j && wire (menu w) (board w) j)=true at b
  rw [wire,menu,if_neg (by omega),echo] at b
  split at b
  · rename_i r
    obtain ⟨i,l,h'⟩ := ((listens _).mp r).2
    have t : Nine.fixed.openAt (3*(j/3)+j%3)=true := by
      rw [Nat.div_add_mod]
      exact ((Bool.and_eq_true _ _).mp b).1
    have v := Nine.Code.unique (u:=j%3) (by omega) l t (Prune.allowed h')
    rwa [←v,Nat.div_add_mod] at h'
  exact False.elim (Bool.false_ne_true ((Bool.and_eq_true _ _).mp b).2)

theorem possible {s : Menu} {x : Row} (e : Fits x cards s) {k : Nat} (b : voice x k=true) :
    Prune.lamp (Nine.fixed.address (k/3)) (k%3)=true := by
  have v := (e.effect (k/3)).output
  have r : (cards (k/3)).admit (pair x cards s (k/3))=
      (carry (control cards) (receive cards s x) (k/3),receive cards s x (k/3)) := rfl
  rw [r,active e k b] at v
  have t : (lights (run x (length*(k/3))))[k%3]?=some true := by
    rw [voice] at b
    have g : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
    rcases g with a|a|a <;> simp only [a,lights,←run_add,offset] at b ⊢ <;> exact congrArg some b
  rw [v] at t
  change Prune.may (cards (k/3)).act (k%3)=true
  rw [Prune.may,Bool.or_eq_true,beq_iff_eq,beq_iff_eq]
  cases q : carry (control cards) (receive cards s x) (k/3)
  · rw [q] at t;exact .inl t
  rw [q] at t;exact .inr t

theorem dark (m : Initial w) {k : Nat} (l : listen k=false) : source w (armed w) k=false := by
  rw [origin]
  apply Bool.eq_false_iff.mpr
  intro b
  have g := admitted m (k/3) (active (loaded w) _ b)
  have r := Reach.closed Nine.fixed Literal.options Prune.lamp g (by omega) (possible (loaded w) b)
  have t := Reach.west Nine.fixed (Prune.allowed g) (i:=k%3) (by omega)
  rw [Nat.div_add_mod,Nine.Code.route,Nat.mul_one,Nat.add_assoc,Nat.add_comm] at r t
  rw [Reach.same] at r
  have v := Nine.fixed.fromEastPeriod (3*k+Nine.fixed.tritAt (k/3)) 1
  rw [Nat.mul_one] at v
  rw [v,Nine.Code.fromEast] at t
  have a := Nine.fixed.tritBound (k/3)
  apply Bool.false_ne_true
  rw [←l,listens]
  refine ⟨?_,_,a,r⟩
  rwa [Nine.Code.fromEast,show (3*k+2)/81=(3*k+Nine.fixed.tritAt (k/3))/81 by omega]

def Live (w : List Token) (x : Row) :=
  ∀k,listen k=true → run x (417222*k-344) 220=source w x k

theorem equivalent (m : Initial w) : Match w (armed w) ↔ Live w (armed w) := by
  constructor
  · intro h k l
    have a := h k
    rwa [register,if_pos l] at a
  intro h k
  rw [register]
  cases l : listen k with
  | false => exact (dark m l).symm
  | true => exact h k l

end Rule30.Penta.Toll.Swift.Hold.Boot.Short
