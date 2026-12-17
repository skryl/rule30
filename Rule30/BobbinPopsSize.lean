import Rule30.BobbinPopsBalance

/-! Exclude empty and double production, then descend to a shorter period. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pops
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 600000

variable {s : State} {f : Stream} {i j h k m n : Nat}

theorem Streamed.positive (g : Streamed s f (s.ones.length+3*n))
    (p : Period f n) (a : 0<n) : 0<total f n := by
  have b := g.width
  rw [emitted.length] at b
  have e := total.mono f (Nat.le_mul_of_pos_right (s.ones.length+3*n) a)
  rw [p.multiple] at e
  by_cases h : total f n=0
  · rw [h,Nat.mul_zero] at e
    omega
  omega

theorem Streamed.subdouble (g : Streamed s f (s.ones.length+3*n))
    (p : Period f n) (a : 0<n) : total f n<2*n := by
  have m := total.bound f n
  by_cases b : total f n=2*n
  · have all (i : Nat) : f i=4 := by
      have u := p.mod 0 i
      rw [Nat.zero_add,Nat.zero_add] at u
      rw [←u]
      exact total.max b (Nat.mod_lt _ a)
    have tail : ∃ xs,block f (s.ones.length+3*n)=4::xs := by
      let r := s.ones.length+3*n-1
      rw [show s.ones.length+3*n=1+r by unfold r;omega,block.slice]
      exact ⟨_,by rw [show block f 1=[f 0] by rfl,all];rfl⟩
    obtain ⟨xs,h⟩ := tail
    have i := g.child (i:=0) (by omega)
    have j := g.child (i:=1) (by omega)
    rw [emitted,h,send.cons,all] at i j
    have q : s.write+2=4 := Option.some.inj i
    have r : s.write+3=4 := Option.some.inj j
    exact False.elim ((show ∀ q : Digit,q+2≠q+3 by decide +kernel) _ (q.trans r.symm))
  omega

theorem Streamed.balanced (g : Streamed s f (s.ones.length+3*n))
    (p : Period f n) (a : 0<n) : total f n=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have b := g.positive p a
    have c := g.subdouble p a
    have d := g.period p a
    by_cases l : total f n<n
    · exact p.balance d b (ih _ l (g.short (by omega)) d b)
    by_cases z : total f n=n
    · exact z
    let r := total f n-n
    have u : 0<r := by unfold r;omega
    have v : r<n := by unfold r;omega
    have e : Period f r := by
      intro i
      rw [←p (i+r),show i+r+n=i+total f n by unfold r;omega,d _]
    exact p.balance e u (ih _ v (g.short (by omega)) e u)

end Rule30.ForwardLoom.Bobbin.Fifo.Pops
