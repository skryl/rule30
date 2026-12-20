import Rule30.LampStopStationWatch

/-!
The latch gives an eight-sample local warning at the moment it goes
low. On a run with at least four initial misses the first warning
is exactly 29 ticks before the unique site 3 report. No trial timer,
east boundary, or observation of the other sites is needed.
-/
namespace Rule30.LampStop.Station.Watch
open Quick Quick.Stop Quick.Stop.Free Quick.Stop.Free.Port
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

variable {x : Row} {k t : Nat}

private def code (p : Nat) : Nat := if p.testBit 4 then 0x45 else 0x12
private def tag (p : Nat) : Nat := if p.testBit 4 then 125 else 39

private theorem table {p : Nat} (l : p=271 ∨ p=319) :
    ∀ j : Fin 8, ∀ i : Fin 8,
      let u := join 1 41 (data p) j.val
      (if i.val<4 then value u (7+i.val) else value (data (tag p)) (i.val-4))=
        (code p).testBit i.val := by
  rcases l with rfl|rfl <;> decide +kernel

private theorem watch (h : Primed x) (e : First (issued x) (k+1)) (l : 3≤k) :
    let z := operand (run x (11*(k+1)))
    (z=39 ∧ sees x (11*k+7) 0x12) ∨ (z=125 ∧ sees x (11*k+7) 0x45) := by
  let y := run x (11*k)
  let p := Look.word y
  let j := Fresh.window y 30 3
  obtain ⟨r,_,u,q⟩ := Look.states h ((Look.flag_at h).mpr ⟨k,l,rfl,e⟩)
  have a : Has y (-11) 44 (join 1 41 (data p) j) :=
    ((start r).append (m:=9) (fun _ hi => Look.read y hi)).append
      (m:=3) (fun _ hi => Fresh.window_bit y 30 hi)
  have v : operand (run x (11*(k+1)))=tag p := by
    rw [Nat.mul_succ,u,tag,Look.read y (by decide)]
    rfl
  have b := input (h.visit e.2)
  rw [v] at b
  have d : sees x (11*k+7) (code p) := by
    intro i hi
    have m := table q ⟨j,Fresh.window_lt y 30 3⟩ ⟨i,hi⟩
    dsimp only at m
    by_cases sm : i<4
    · rw [if_pos sm] at m
      rw [Nat.add_assoc,run_add,sense a (by omega) (by omega)]
      exact m
    rw [if_neg sm] at m
    rw [show 11*k+7+i=11*(k+1)+(i-4) by omega,run_add,sense b (by omega) (by omega)]
    exact m
  dsimp only
  rw [v]
  change p=271 ∨ p=319 at q
  rcases q with w|w <;> rw [w] at d ⊢
  · exact Or.inl ⟨rfl,d⟩
  exact Or.inr ⟨rfl,d⟩

theorem hit (h : Primed x) (e : First (issued x) k) (l : 4≤k) :
    first x (11*k+3) ∧
      ((operand (run x (11*k))=39 ∧ sees x (11*k-4) 0x12) ∨
       (operand (run x (11*k))=125 ∧ sees x (11*k-4) 0x45)) := by
  obtain _|k := k
  · omega
  have a := watch h e (by omega)
  rw [show 11*(k+1)-4=11*k+7 by omega]
  refine ⟨⟨⟨by omega,?_⟩,fun _ m => quiet h e.2 m⟩,a⟩
  rw [show 11*(k+1)+3-7=11*k+7 by omega]
  exact a.imp And.right And.right

theorem first_iff (h : Primed x) (l : eligible x 4) :
    first x t ↔ ∃ k,First (issued x) k ∧ t=11*k+3 := by
  have valid : ∀ k,First (issued x) k → 4≤k := by
    intro k f
    exact Nat.le_of_not_lt (fun m => Bool.false_ne_true ((l _ m).symm.trans f.1))
  constructor
  · intro a
    have u : ∃ k,issued x k=true := by
      apply Classical.byContradiction
      intro e
      have w : eligible x (t+1) := fun j _ =>
        Bool.eq_false_iff.mpr (fun y => e ⟨j,y⟩)
      exact quiet h w (by omega) a.1
    obtain ⟨k,e⟩ := earliest u
    have y := (hit h e (valid _ e)).1
    exact ⟨k,e,by
      have m : ¬t<11*k+3 := fun s => y.2 t s a.1
      have n : ¬11*k+3<t := fun s => a.2 _ s y.1
      omega⟩
  rintro ⟨k,e,rfl⟩
  exact (hit h e (valid _ e)).1

theorem report (h : Primed x) (l : eligible x 4) :
    first x t ↔ reports x (t+29) := by
  rw [first_iff h l,h.exact.2.2.2]
  have time : ∀ k,First (issued x) k → arrival x k=11*k+32 := by
    intro k e
    have m : 4≤k := Nat.le_of_not_lt (fun u => Bool.false_ne_true ((l _ u).symm.trans e.1))
    have v := Lead.timing h e
    omega
  constructor
  · rintro ⟨k,e,rfl⟩
    exact ⟨_,e,by have := time k e;omega⟩
  rintro ⟨k,e,m⟩
  exact ⟨_,e,by have := time k e;omega⟩

end Rule30.LampStop.Station.Watch
