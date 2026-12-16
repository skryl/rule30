import Rule30.DoubleRelayBobbinTrackQuietLeakBack

/-! A necessary escape from the preload identity. With the same
initial aperture, opposite answer bits force a permanent distinction
farther east than the entire common receiving interval. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Leak
set_option Elab.async false

variable {x y : Row} {t : Nat} {j : Int}

theorem spare (u : eastFinite x) (v : eastFinite y)
    (same : x (j-↑t)=y (j-↑t)) (e : run x t j≠run y t j)
    (r : Nat) (h : ∀i,j<i → i≤j+↑r → run x t i=run y t i) :
    ∃d : Nat,r<d ∧ ∀s : Nat,Rightmost (run x s) (run y s) (j-↑t+↑s+↑d) := by
  obtain ⟨p,g⟩ := u
  obtain ⟨q,f⟩ := v
  have ne : x≠y := by rintro rfl;exact e rfl
  obtain ⟨m,a⟩ := exists_rightmost (r:=max p q) ne
    (fun i l => (g _ (by omega)).trans (f _ (by omega)).symm)
  have b := a.after t
  have l : j<m+↑t := by
    rcases Int.lt_trichotomy j (m+↑t) with l|l|l
    · exact l
    · rw [show j-↑t=m by omega] at same
      exact False.elim (a.1 same)
    exact False.elim (e (b.2 _ l))
  have d : j+↑r<m+↑t := by
    by_cases d : m+↑t≤j+↑r
    · exact False.elim (b.1 (h _ l d))
    omega
  refine ⟨(m+↑t-j).toNat,by omega,fun s => ?_⟩
  rw [show j-↑t+↑s+↑(m+↑t-j).toNat=m+↑s by omega]
  exact a.after s

theorem two (u : eastFinite x) (v : eastFinite y)
    (same : x (j-↑t)=y (j-↑t)) (e : run x t j≠run y t j)
    (next : run x t (j+1)=run y t (j+1)) :
    ∃d : Nat,2≤d ∧ ∀s : Nat,Rightmost (run x s) (run y s) (j-↑t+↑s+↑d) :=
  spare u v same e 1 (fun i l g => by rwa [show i=j+1 by omega])

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Leak
