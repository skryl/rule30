import Rule30.PentaTollSwiftWakeClosedAlarm

/-!
The moving counter and the closed stationary counter keep running
on the same row. At every stationary state of the three-cycle,
every finite assignment of the moving digits occurs arbitrarily
late. This includes zero reports driven by an earlier carry.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Closed
open Transit.Front
open Chart (Pair)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

variable {x : Row} {m : Mode} {s : Pair} {r : Nat → Int}

theorem Ready.change (h : Ready x m s) (k : Nat) :
    Change x k ∨ Change x (k+1) := by
  have choice (s : Pair) :
      (next m s).1≠s.1 ∨ (next m (next m s)).1≠(next m s).1 := by
    obtain ⟨q,b⟩ := s
    cases m <;> cases q <;> cases b <;> decide
  have v := choice (pairAt x k)
  rw [←h.step,←h.step] at v
  simpa only [Change,pairAt,Nat.mul_succ] using v

theorem Ready.rays (h : Ready x m s) {b : Int} (z : Clear x b) :
    ∃ r, Rays x 1 r ∧ Rays x 69537 r ∧
      ∀ i, (5:Int)-↑(69537*2^i:Nat)-139074≤r i ∧ r i<b := by
  have pick (i : Nat) : ∃ j, Rightmost (Ruler.frame x (69537*2^i)) x j ∧
      (5:Int)-↑(69537*2^i:Nat)-139074≤j ∧ j<b := by
    rcases h.change (2^i) with a|a
    · obtain ⟨j,c,e,f⟩ := located h.west z (Nat.two_pow_pos i) (Nat.le_refl _) a
      exact ⟨j,c,by omega,f⟩
    obtain ⟨j,c,e,f⟩ := located h.west z (Nat.two_pow_pos i) (Nat.le_succ _) a
    exact ⟨j,c,by omega,f⟩
  let r (i : Nat) := Classical.choose (pick i)
  have u : Rays x 69537 r := fun i => (Classical.choose_spec (pick i)).1
  exact ⟨r,unit u z,u,fun i => (Classical.choose_spec (pick i)).2⟩

theorem register (m : Mode) (s : Pair) :
    ∃ r, Rays (row m s) 1 r ∧ Rays (row m s) 69537 r ∧
      (∀ i, (5:Int)-↑(69537*2^i:Nat)-139074≤r i ∧ r i<16) ∧
      ∀ i : Fin 8,r i.val=address i.val := by
  have e := loaded m s
  obtain ⟨r,h,v,f⟩ := (ready m s).rays e.empty
  exact ⟨r,h,v,f,e.addresses h⟩

private theorem nonzero (n : Nat) : 2^n%3≠0 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ];omega

private theorem choose (a n d : Nat) (l : d<3) :
    ∃ j,(a+2^n*j)%3=d := by
  have e := nonzero n
  have f : ∀ u v w : Fin 3, v.val≠0 →
      (u.val+v.val*0)%3=w.val ∨ (u.val+v.val*1)%3=w.val ∨ (u.val+v.val*2)%3=w.val := by
    decide +kernel
  have g := f ⟨a%3,by omega⟩ ⟨2^n%3,by omega⟩ ⟨d,l⟩ e
  have lift (j : Nat) (k : j<3) (p : (a%3+2^n%3*j)%3=d) :
      (a+2^n*j)%3=d := by
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt k]
    rw [Nat.add_mod] at p
    simpa only [Nat.mod_mod] using p
  rcases g with p|p|p
  · exact ⟨0,lift 0 (by decide) p⟩
  · exact ⟨1,lift 1 (by decide) p⟩
  exact ⟨2,lift 2 (by decide) p⟩

theorem complete (h : Ready x .three s) (v : Rays x 69537 r)
    (n lower d : Nat) (l : d<3) (w : Arithmetic.Tape) :
    ∃ k, lower≤k ∧ value .three (pairAt x k)=d ∧
      ∀ j,j<n → run x (69537*k) (r j+↑(69537*k:Nat))=w j := by
  let a := find x 69537 r 0 0 w n
  obtain ⟨j,e⟩ := choose (value .three s+(a+2^n*lower)) n d l
  let k := a+2^n*(lower+j)
  have g : lower≤2^n*lower := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  refine ⟨k,by unfold k;rw [Nat.mul_add];omega,?_,?_⟩
  · rw [h.count,modulus,show k=a+2^n*lower+2^n*j by unfold k;rw [Nat.mul_add,Nat.add_assoc]]
    omega
  intro i u
  have r0 := v.appears 0 0 n (lower+j) w i u
  simpa only [Transit.Front.sample,Nat.pow_zero,Nat.mul_one,Nat.zero_add,Ruler.frame,k,a] using r0

theorem reporting (h : Ready x .three s) (v : Rays x 69537 r)
    (n lower : Nat) (w : Arithmetic.Tape) :
    ∃ k, lower≤k ∧
      run x (69537*k+1) 2=true ∧ Toll.sparse (run x) (bell (k+1)) ∧
      ∀ j,j<n → run x (69537*(k+1)) (r j+↑(69537*(k+1):Nat))=w j := by
  obtain ⟨k,l,z,d⟩ := complete h v n (lower+1) 0 (by decide) w
  cases k with
  | zero => omega
  | succ k =>
    have a := (report h (k+1)).mpr z
    exact ⟨k,by omega,(afterCarry h k).mp a,a,d⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Closed
