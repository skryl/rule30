import Rule30.TrackLyricWatch

/-! A returning west cannot hide arbitrarily long blocks of zeros
before a known high. The first high after a gap of twice the return
time would put a new high inside the gap at the next return. -/
namespace Rule30.TrackLyric.Far
open Penta.Toll.East.StrikeGrid.Fifo
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 900

theorem left (x : Row) (j : Int) (n : Nat) (h : x j=true)
    (z : ∀i,j-2*n≤i → i<j → x i=false) :
    run x n (j-n)=true := by
  induction n generalizing x j with
  | zero => simpa [run]
  | succ n ih =>
    rw [Nat.add_comm,run_add,show j-↑(1+n:Nat)=j-1-n by omega]
    apply ih
    · rw [run,run,step,z _ (by omega) (by omega),z _ (by omega) (by omega),
        show j-1+1=j by omega,h]
      rfl
    intro i l u
    rw [run,run,step,z _ (by omega) (by omega),z _ (by omega) (by omega),
      z _ (by omega) (by omega)]
    rfl

theorem present : Watch.stock 1=true := by
  have z := (Drain.seed []).data 1 (by decide)
  rw [show (0:Int)+↑(1:Nat)=1 by decide] at z
  exact z.symm.trans (by decide)

theorem high (T : Nat) : ∃r : Nat,r≤1048576 ∧ Watch.stock (-1-T-r)=true := by
  apply Classical.byContradiction
  intro bad
  have gap (i : Int) (l : -1-T-1048576≤i) (u : i≤-1-T) : Watch.stock i=false := by
    cases z : Watch.stock i with
    | false => rfl
    | true =>
      exact False.elim (bad ⟨(-1-T-i).toNat,by omega,by
        rwa [show -1-T-↑(-1-T-i).toNat=i by omega]⟩)
  have more (n : Nat) (l : n≤T+2) : Watch.stock (-1-T+n)=false := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      let j : Int := -1-T+n
      have prev (i : Int) (a : j-1048576≤i) (b : i<j) : Watch.stock i=false := by
        by_cases u : i≤-1-T
        · exact gap i (by unfold j at a;omega) u
        have g := ih (i+1+T).toNat (by unfold j at b;omega) (by unfold j at b;omega)
        rwa [show -1-T+↑(i+1+T).toNat=i by omega] at g
      change Watch.stock j=false
      cases e : Watch.stock j with
      | false => rfl
      | true =>
        have f := left Watch.stock j 524288 e (fun i h u => prev i (by omega) u)
        have a := (Watch.common [] 1 (j-524288) (by unfold j;omega))
        rw [Nat.mul_one] at a
        exact False.elim (Bool.false_ne_true
          ((prev (j-524288) (by omega) (by omega)).symm.trans (a.symm.trans f)))
  have b := more (T+2) (Nat.le_refl _)
  rw [show -1-(T:Int)+↑(T+2:Nat)=1 by omega] at b
  exact Bool.false_ne_true (b.symm.trans present)

theorem before {x : Row} {t T : Nat} (l : t<T)
    (w : ∀j,j<0 → run x T j=Watch.stock j) :
    ∃r : Nat,r<2*T+1048577 ∧ run x t (-1-t-r)=false := by
  obtain ⟨r,a,g⟩ := high T
  apply Classical.byContradiction
  intro bad
  have all (j : Int) (lo : -1-T-r-↑(T-t:Nat)≤j) (hi : j≤-1-T-r+↑(T-t:Nat)) :
      run x t j=true := by
    cases z : run x t j with
    | true => rfl
    | false =>
      exact False.elim (bad ⟨(-1-t-j).toNat,by omega,by
        rwa [show -1-t-↑(-1-t-j).toNat=j by omega]⟩)
  have e : run (run x t) (T-t) (-1-T-r)=run (fun _ => true) (T-t) (-1-T-r) :=
    light_cone all
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt l),w _ (by omega),g,
    show T-t=T-t-1+1 by omega,Look.gone] at e
  exact Bool.false_ne_true e.symm

end Rule30.TrackLyric.Far
