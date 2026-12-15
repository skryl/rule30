import Rule30.HiddenTileIvyGapClock

/-! A single finite detector for every gap. The generated
symbol is reached after arbitrarily many unsuccessful visits
to the marked phase. Another one can be supplied every cycle. -/
namespace Rule30.HiddenTile.Ivy.Gap
open Fifo (config line loss)
open Twig (Raw Strike)

variable {x : Row} {n m a : Nat} {c : Bool}

theorem Loaded.miss (g : Loaded x n c true) (z : c=true ∨ m=0) (l : a<n+1) :
    let k := span n*m+(2*a+1)
    (config (program n c) [true] k).phase=(Gap.target n c).mark ∧
    read x n k=payload (zeros n-2*a) ∧
    Raw (aperture x k) false ∧ ¬occupied x k ∧ ¬marked n c true k := by
  dsimp only
  have e : 2*a<zeros n := by unfold zeros;omega
  obtain ⟨h,b,y⟩ := g.blanks z e
  have f := waits z e
  have v : line (program n c) [true] (span n*m+(2*a+1))≠[] := by
    rw [f]
    simp [payload]
  refine ⟨?_,h,b,y,?_⟩
  · rw [Fifo.phase v,Fin.ext_iff]
    change (span n*m+(2*a+1))%2=1
    rw [←parity n,place _ _ _ (by unfold span last;omega)]
    omega
  rw [every,place _ _ _ (by unfold span last;omega)]
  unfold last
  omega

theorem Loaded.response (g : Loaded x n c true) (z : c=true ∨ m=0) :
    let k := span n*m+last n
    (config (program n c) [true] k).phase=(Gap.target n c).mark ∧
    read x n k=[true] ∧ Raw (aperture x k) true ∧ occupied x k ∧
      riseAt (run x) 0 (anchor (span n*m+zeros n)+18) := by
  obtain ⟨a,b,e,f,u⟩ := g.returning z
  exact ⟨f.1,a,b,e,u⟩

theorem Loaded.dependence (g : Loaded x n c true) (z : c=true ∨ m=0)
    {d j : Nat} (v : Strike d j) :
    let t := anchor (span n*m+zeros n)+18
    riseAt (run x) 0 t ∧
      (∀u,t≤u → ¬riseAt (veto x (span n*m) d j) 0 u) ∧
      ∀u,t≤u → ¬riseAt (veto x (span n*m+last n) d j) 0 u := by
  obtain ⟨_,_,_,a,e⟩ := g.response z
  refine ⟨e,?_,?_⟩
  · intro u l f
    have b := ((g.censored (g.start z).1 v u).mp f).2
    unfold anchor period at *
    omega
  intro u l f
  have b := ((g.censored a v u).mp f).2
  unfold anchor period last at *
  omega

theorem experiment (n : Nat) (c : Bool) :
    ∃e : Encoding,(∀j,e.row [true] j≠e.row [false] j ↔ j=16856) ∧
      (∀b,Loaded (e.row [b]) n c b) ∧
      (∀b t,riseAt (run (e.row [b])) 0 t ↔
        ∃q,t=anchor q+18 ∧ marked n c b (q+1)) ∧
      (∀b,((∃t,loss (run (e.row [b])) (span n) t) ↔
        Halts CTS.next CTS.halted (CTS.initial (program n c) [b]))) ∧
      (∀t,¬riseAt (run (e.row [false])) 0 t) ∧
      (riseAt (run (e.row [true])) 0 (anchor (zeros n)+18) ∧
        ∀t,t<anchor (zeros n)+18 → ¬riseAt (run (e.row [true])) 0 t) ∧
      ∀b k d j,occupied (e.row [b]) k → Strike d j → ∀t,
        (riseAt (veto (e.row [b]) k d j) 0 t ↔
          riseAt (run (e.row [b])) 0 t ∧ t+period<anchor k+18) := by
  obtain ⟨e,g,h⟩ := installation n c
  exact ⟨e,h,g,fun b => (g b).reports,fun b => (g b).halts,(g false).dark,
    (g true).first,fun b _ _ _ => (g b).censored⟩

end Rule30.HiddenTile.Ivy.Gap
