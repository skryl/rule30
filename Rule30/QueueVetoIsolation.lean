import Rule30.QueueVetoIsolationTable

/-! In two ordinary runs, a late fifth-bit warning forces first
contact in any synchronized quiet copy with the same surrounding strip. -/
namespace Rule30.QueueVeto.Gate
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed MovingLink Ancestry
variable {x : Row} {b : Int} {p t z : Nat}
namespace Dual

variable {y : Row} {d : Int} {a s : Nat}

def Same (x y : Row) (b d : Int) (n : Nat) :=
  ∀ j : Nat, j<n → j≠4 → y (d+1+↑j)=x (b+1+↑j)

private theorem differ (h : Same x y b d 14) (r : x (b+5)=true)
    (s : y (d+5)=false) (w : Has x (b+1) 14 z) : Has y (d+1) 14 (z ^^^ 16) := by
  have a : ∀ j : Fin 14, (16:Nat).testBit j.val=decide (j.val=4) := by decide
  intro j hj
  rw [Nat.testBit_xor,a ⟨j,hj⟩,w _ hj]
  by_cases e : j=4
  · rw [show b+1+↑j=b+5 by omega,show d+1+↑j=d+5 by omega,r,s]
    simp [e]
  rw [h _ hj e]
  simp [e]

private theorem first (h : Loaded x b 9 z) (m : inspect on 8 3 z=true) : First x b 8 := by
  obtain ⟨a,_,k,r⟩ := inspected m b
  have f := h.clean (by decide) a
  refine ⟨⟨f.2.current,?_⟩,fun j l => (f.1 j l).2⟩
  rw [h.replay _ _ (by omega),r,top]
  exact k

private theorem past (h : Quiet y d s) (u : First (run y s) d 8) : First y d (s+8) := by
  refine ⟨by rw [run_add]; exact u.1,?_⟩
  intro i hi
  by_cases c : i<s
  · exact h _ c
  rw [show i=s+(i-s) by omega,run_add]
  exact u.2 _ (by omega)

theorem forced (l : Lower x b p) (r : Lower y d a) (u : First x b (t+8))
    (h : Quiet y d s) (f : (a+s)%13=3) (k : 19≤t) (g : 3≤s)
    (m : Same (run x t) (run y s) b d 14) :
    (6≤s → run y s (d+5)=true) ∧ First y d (s+8) := by
  have e := (synchronizes l u (by omega)).1
  have q : Quiet x b t := fun i j => u.2 i (by omega)
  obtain ⟨_,v,j,w⟩ := accepted l u (by omega)
  have a := (classify l u (by omega)).1
  have phase := (wall r h).phase (u:=3) f
  cases z : run y s (d+5) with
  | true =>
    have check : ∀ v∈words, inspect on 8 3 v=true := by decide +kernel
    refine ⟨fun _ => rfl,past h (first ⟨phase,?_⟩ (check v j))⟩
    intro i hi
    rw [w i hi]
    by_cases c : i=4
    · rw [show b+1+↑i=b+5 by omega,show d+1+↑i=d+5 by omega,a,z]
    rw [m i (by omega) c]
  | false =>
    obtain ⟨n,o,bits⟩ := read (run x t) (b+1+↑(9:Nat)) 5
    have bnd := w.append bits
    have other := differ m a z bnd
    have dly : ¬need v≤s := fun c => incompatible l r q h (by omega) f k c j ⟨n,o⟩ bnd other
    have enough : need v=6 := by
      have cases : need v=3 ∨ need v=6 := by unfold need; split <;> simp
      omega
    have check : ∀ v∈words, need v=6 → inspect on 8 3 (v ^^^ 16)=true := by decide +kernel
    have same : ∀ v∈words, ∀ i : Fin 32,
        agree 9 (join 1 9 v i.val ^^^ 16) (v ^^^ 16)=true := by decide +kernel
    have low := other.replace (by decide) (same v j ⟨n,o⟩)
    refine ⟨fun c => False.elim (dly (by omega)),?_⟩
    exact past h (first ⟨phase,low⟩ (check v j enough))

end Dual
end Rule30.QueueVeto.Gate
