import Rule30.CompassBellApertureSevenSoundPortStrideChoice

/-! Small transfer certificates for changing a generated symbol.
Each step checks both possible fresh eastern bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride.Audit
open Packet

variable {d e : Stage} {x : Row} {b : Int} {k i p t : Nat} {l : List Stage}

def chain (p : Nat) (d : Stage) : List Stage → Stage → Bool
  | [],e => d.valid e p
  | r::rs,e => d.valid r p && chain (p+1) r rs e

theorem follows (q : chain p d l e=true) (h : Lower x b p) (s : d.holds x b) :
    trace x b p (l.length+1) ∧ e.holds (run x (l.length+1)) b := by
  induction l generalizing x d p with
  | nil =>
    obtain ⟨a,v,w⟩ := Stage.advance h s q
    exact ⟨⟨fun i hi=>by rw [show i=0 by simp at hi;omega];exact ⟨h,a⟩,v⟩,w⟩
  | cons r rs ih =>
    rw [chain,Bool.and_eq_true] at q
    obtain ⟨a,v,w⟩ := Stage.advance h s q.1
    obtain ⟨⟨f,g⟩,k⟩ := ih q.2 v w
    rw [List.length_cons,show rs.length+1+1=1+(rs.length+1) by omega,run_add]
    refine ⟨⟨?_,?_⟩,k⟩
    · intro i hi
      cases i with
      | zero => exact ⟨h,a⟩
      | succ j =>
        rw [show j+1=1+j by omega,run_add,←Nat.add_assoc]
        exact f _ (by omega)
    rw [run_add,←Nat.add_assoc p 1 (rs.length+1)]
    exact g

theorem lowerFlip (h : Lower x b p) (i : Nat) :
    Lower (Sentry.flip x (b+1+↑i)) b p := by
  intro j
  rw [Sentry.flip,Tower.trial,if_neg (by omega),h]

theorem raised (h : Locked x b p) (r : d.width=11)
    (q : ∀z∈safe (p%13), (z ^^^ 2^i) ∈ d.free.map d.val) :
    d.holds (Sentry.flip x (b+1+↑i)) b := by
  obtain ⟨_,z,u,f⟩ := h
  obtain ⟨a,g,w⟩ := List.mem_map.mp (q z u)
  refine ⟨a,g,?_⟩
  rw [w,r]
  intro j l
  rw [Nat.testBit_xor,Nat.testBit_two_pow,f _ l,Sentry.flip,Tower.trial]
  by_cases v : i=j
  · subst j;simp
  simp [v,show b+1+↑j≠b+1+↑i by omega]

theorem low {z : Nat} (s : d.holds x b) (r : k≤d.width)
    (q : ∀v∈d.free,d.val v%2^k=z) :
    Has x (b+1) k z := by
  obtain ⟨a,g,w⟩ := s
  intro i l
  rw [←q a g,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact w _ (by omega)

theorem thenTrace (h : trace x b p t) (u : trace (run x t) b (p+t) k) :
    trace x b p (t+k) := by
  refine ⟨?_,?_⟩
  · intro j l
    by_cases q : j<t
    · exact h.1 _ q
    rw [show j=t+(j-t) by omega,run_add,←Nat.add_assoc]
    exact u.1 _ (by omega)
  rw [run_add,←Nat.add_assoc]
  exact u.2

theorem lit (h : trace x b p t) (q : Has (run x t) (b+1) 1 1)
    (a : (p+t)%13=11) : First x b t := by
  have e := q 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at e
  exact ⟨⟨by rw [h.2.current,clock,a];rfl,e.symm⟩,fun j l=>(h.1 j l).2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride.Audit
