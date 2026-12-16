import Rule30.ForwardLoomRunnelWitness

/-! From the release onward the same physical site has period
73,722. The accepting phase suppresses exactly one high per
period, and contains 0110 on four adjacent sites at every return. -/
namespace Rule30.ForwardLoom.Runnel
open HiddenTile.Holly (Phase)
open HiddenTile.Holly.Home.Nine
open Plait (period6 result intact)

def gaps (s t : Nat) := ∃k,t=s+(period6*k+1438)

variable {x y : Row} {d i j n : Nat} {b : Bool}

theorem follow (g : Plait.Ready x ring (result b)) (k : Nat) :
    Plait.Ready (run x (period6*k)) ring (result b) := by
  have e : Seven.shifted (Plait.control ring) (6*k)=Plait.control ring := by
    funext r
    rw [Seven.shifted,Plait.control,Plait.control,show (6*k+r)%6=r%6 by omega]
    rfl
  have h := Seven.rebased (Plait.Ready.after g k)
  rwa [repeatsEnd,e] at h

theorem returns (g : Plait.Ready x ring (result b)) (t : Nat) :
    run x (period6+t) sensor=run x t sensor := by
  rw [run_add,←Nat.mul_one period6]
  exact Seven.commonTrace (follow g 1) g t

theorem packet (g : Plait.Ready x ring (result b)) :
    Retry.packet x ↔ b=true := by
  rw [Retry.packet,show x 4=_ from Plait.bit g 4 (by decide),
      show x 5=_ from Plait.bit g 5 (by decide),show x 6=_ from Plait.bit g 6 (by decide),
      show x 7=_ from Plait.bit g 7 (by decide)]
  cases b <;> decide

theorem level (g : Plait.Ready x ring (result b)) :
    run x 1438 sensor=(!b) := by
  rw [show 1438=anchor 0+486 by rfl,Aligned.hears g _ _ (by decide)]
  cases b <;> decide

theorem lost (g : Plait.Ready x ring (result b)) (h : Plait.Ready y ring (result false))
    (t : Nat) : run x t sensor≠run y t sensor ↔ b=true ∧ gaps 0 t := by
  constructor
  · intro u
    apply Classical.byContradiction
    intro l
    apply u
    apply Aligned.trace g h
    intro m e
    rw [Plait.probeAt,Plait.probeAt]
    apply iff_of_false
    · rintro ⟨k,rfl,_,a⟩
      rw [repeatsEnd] at a
      exact l ⟨by cases b <;> first | rfl | contradiction,k,
        by unfold period at e;unfold period6;omega⟩
    rintro ⟨k,_,_,a⟩
    rw [repeatsEnd] at a
    contradiction
  rintro ⟨e,k,rfl⟩
  rw [Nat.zero_add,run_add,run_add y,level (follow g k),level (follow h k),e]
  decide

theorem Loaded.receipt (g : Loaded x d i j n) (k : Nat) :
    Retry.packet (run x (duration d n+period6*k)) ↔ intact (i+1) (j+1) n=true := by
  have u := Ready.finish g
  rw [verdict,runTime] at u
  rw [run_add]
  exact packet (follow u k)

theorem Loaded.loop (g : Loaded x d i j n) (t : Nat) :
    run x (duration d n+(period6+t)) sensor=run x (duration d n+t) sensor := by
  have u := Ready.finish g
  rw [verdict,runTime] at u
  rw [run_add,run_add x]
  exact returns u t

theorem Loaded.loss (g : Loaded x d i j n) (h : Ready y (track d i j n) 6) (t : Nat) :
    run x t sensor≠run y t sensor ↔ intact (i+1) (j+1) n=true ∧ gaps (duration d n) t := by
  by_cases l : t<duration d n
  · exact iff_of_false (fun f => f (Ready.same g h (by rw [runTime];exact l)))
      (by rintro ⟨_,_,e⟩;omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  have u := Ready.finish g
  have v := h.finish
  rw [verdict,runTime] at u
  rw [rejected,runTime] at v
  rw [run_add,run_add y,Runnel.lost u v,gaps,gaps]
  simp

end Rule30.ForwardLoom.Runnel
