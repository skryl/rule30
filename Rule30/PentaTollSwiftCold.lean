import Rule30.PentaTollSwiftEast
import Rule30.PentaTollSwiftDelay

/-! At every complete source step a leading silent interval grows
at least ninefold. In particular the waits can all start with both
registers low, at exactly the original western program phase. -/
namespace Rule30.Penta.Toll.Swift.Nine
open Triad (Token beginAt)
set_option Elab.async false
variable {Q : Type} {c : Code (Token Q)} {u : Sender Q}
variable {x : Row} {d j n : Nat} {s : Two.Config Q}

def Quiet (p : Program) (x : Row) (j n : Nat) :=
  ∀i,i<n → receive p x (j+i)=false

theorem Mounted.quiet (h : Mounted c u x d) (b : Quiet u.program x j n) :
    Quiet u.program x (d+9*j) (9*n) := by
  intro i l
  apply Bool.eq_false_iff.mpr
  intro a
  have t := h.channel.copy (3*j+i/3) (i%3) (by omega)
  rw [show d+3*(3*j+i/3)+i%3=d+9*j+i by omega] at t
  have high := admittedHigh h.ready _ (t.mp a).2
  rw [show (3*j+i/3)/3=j+i/9 by omega,b _ (by omega)] at high
  contradiction

theorem Loaded.waits (a : Loaded c u s x d) (g : Quiet u.program x 0 n) (p : 0<n)
    (m : Nat) :
    ∃i,m≤c.period*i ∧ Fits (scene x (c.period*i)) u.program ∧
      Quiet u.program x (c.period*i) (n*9^m) := by
  induction m generalizing x s d n with
  | zero =>
    refine ⟨0,Nat.zero_le _,?_,?_⟩
    · rw [Nat.mul_zero,scene,Nat.mul_zero,run]
      exact a.1.ready
    rwa [Nat.mul_zero,Nat.pow_zero,Nat.mul_one]
  | succ m ih =>
    obtain ⟨k,l,f,_⟩ := a.step
    have b : Quiet u.program x k (9*n) := by
      rcases l with rfl|rfl
      · simpa only [Nat.mul_zero,Nat.add_zero] using a.1.quiet g
      have t := a.1.quiet (a.1.quiet (a.1.quiet (a.1.quiet g)))
      intro i h
      rw [show 820*d=d+9*(d+9*(d+9*(d+9*0))) by omega]
      exact t i (by omega)
    have t := shiftedReceive a.1.periodic f.aligned f.low
    have e : Quiet u.program (scene x k) 0 (9*n) := by
      intro i l
      rw [t,Nat.zero_add]
      exact b _ l
    obtain ⟨i,y,q,v⟩ := ih (a.1.reentry f) e (by omega)
    obtain ⟨r,z⟩ := f.aligned
    have extra := a.1.channel.pos
    refine ⟨r+i,by rw [Nat.mul_add,←z];omega,?_,?_⟩
    · rw [Nat.mul_add,←z,scene,Nat.mul_add,run_add]
      exact q
    intro h l
    have u := v h (by rwa [show 9*n*9^m=n*9^(m+1) by
      rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm 9 n,Nat.mul_assoc,
        Nat.mul_comm 9,←Nat.mul_assoc]])
    rw [t] at u
    rw [Nat.mul_add,←z,Nat.add_assoc]
    exact u

theorem Loaded.dense (a : Loaded c u s x d) : Idle.Dense x u.program c.period 8 x := by
  intro m
  have zero : Quiet u.program x 0 1 := by
    intro i h
    rw [show i=0 by omega]
    simp [receive,contacts]
  obtain ⟨i,l,f,b⟩ := a.waits zero (by decide) m
  have z : m<9^m := Nat.lt_pow_self (by decide)
  rw [Nat.one_mul] at b
  exact ⟨i,l,fun j h => b j (by omega),common a.1.ready f⟩


theorem Format.dense (a : Format c u) (e : Fits x u.program)
    (l : c.Line (beginAt u.s) (receive u.program x) (voice x)) :
    Idle.Dense x u.program c.period 8 x := by
  let n := c.period*(beginAt u.s).length
  have b : Loaded c u u.s (scene x n) (c.period+8*n) := a.start e l
  have s : ∃i,n=c.period*i := ⟨_,rfl⟩
  have low := l.blank (admittedHigh e) n (Nat.le_refl _)
  intro k
  obtain ⟨i,h,v,g⟩ := b.dense k
  refine ⟨(beginAt u.s).length+i,by rw [Nat.mul_add];omega,?_,?_⟩
  · intro j m
    have t := v _ m
    rw [shiftedReceive a.periodic s low] at t
    rw [Nat.mul_add,Nat.add_assoc]
    exact t
  intro z f
  rw [Nat.mul_add,scene,Nat.mul_add,run_add]
  exact (common e b.1.ready z f).trans (g z f)

end Rule30.Penta.Toll.Swift.Nine
