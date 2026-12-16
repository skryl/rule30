import Rule30.PentaPulseMass

/-! Uniform queue occupancy at every scheduled report, including
during the initial delay and indefinitely after a halt. -/
namespace Rule30.Penta.Pulse
set_option Elab.async false
open HiddenTile.Ivy.Fifo (line)
open Twin (Timing date bits scheduled capacity warmup)
open Counter (Program)
variable {Q : Type} [DecidableEq Q] {p : Program Q}

structure Thick (d : Timing p) : Prop where
  payload : 0<d.P.length
  frame : 527≤d.F
  wide : 20*d.F ≤ d.A

theorem thick_compile {n : Nat} (u : Program (Fin n)) : Thick (compile u) := by
  refine ⟨positive_directory _ _ _ (Twin.output_length u),?_,certified u⟩
  change 527≤Tempo.F (Twin.alphabet n)
  rw [Tempo.F]
  omega

theorem thick : Thick timing := thick_compile _

theorem reserve_width (d : Timing p) (g : Thick d) (s : Two.Config Q)
    {h : Nat} (e : 2^s.x+2^s.y+3≤h) (n : Nat) :
    d.F*(4*(4^n*h)) ≤ (line (Binary.source d.P) (Twin.bits d s h) (date d h n)).length := by
  obtain ⟨w,r,a⟩ := Twin.arrives d s h e n
  obtain ⟨v,_,f,k,_,_,_⟩ := r.step
  have l : 0<4^n*h :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.lt_of_lt_of_le (Nat.succ_pos _) e)
  have b := (d.plain l f a).1
  have vlen : v.length = 4*(4^n*h) := by
    obtain ⟨x,y,_,_,_,_,_,hx,hy,_,_,_,_,rfl,_⟩ := k
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have j : 7≤(d.tape v).length := by
    rw [d.width,vlen]
    have := Nat.mul_le_mul_right (4*(4^n*h)) g.frame
    omega
  have z := reserve b g.payload j
  rw [d.width,vlen,Twin.plain_date] at z
  exact z

theorem scheduled_width (d : Timing p) (g : Thick d) (s : Two.Config Q)
    {m : Nat} (e : 2^s.x+2^s.y+3≤capacity m) (j : Nat) :
    d.F*(4*4^j) ≤ (line (Binary.source d.P) (scheduled d s m) (date d 1 j)).length := by
  by_cases k : j<2*m
  · have y := Twin.before_start d g.wide k
    rw [scheduled,Twin.delay_left _ _ (Nat.le_of_lt y),Twin.delay,List.length_append,
      Twin.initial_length d s _ e]
    have u : 4*4^j≤capacity m := by
      rw [Nat.mul_comm,←Nat.pow_succ,capacity]
      exact Nat.pow_le_pow_right (by decide) k
    have t := Nat.mul_le_mul_left d.F u
    rw [Nat.mul_assoc 10]
    omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  rw [scheduled,Twin.aligned d g.wide,Twin.delay_right _ _ (Twin.warmup_mod d m),
    Nat.pow_add,←capacity,Nat.mul_comm (capacity m)]
  exact reserve_width d g s e n

theorem universal_width (d : Timing p) (g : Thick d) (s : Two.Config Q) (j : Nat) :
    527*(4*4^j) ≤ (line (Binary.source d.P) (Twin.install d s) (date d 1 j)).length :=
  Nat.le_trans (Nat.mul_le_mul_right _ g.frame)
    (scheduled_width d g s (Twin.fits s.x s.y) j)

theorem width (a : Two.CM.Table) (v : Two.CM.State) (j : Nat) :
    527*(4*4^j) ≤ (line source (input a v) (tick j)).length :=
  universal_width timing thick
    (DoubleRelay.Bobbin.Universal.initial (Two.CM.program a) (Two.CM.start a v)) j

end Rule30.Penta.Pulse
