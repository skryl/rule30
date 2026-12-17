import Rule30.TrackFlagSoloPath

/-! The forbidden one-ray word 00100 locates every possible pause. -/
namespace Rule30.TrackPairRead.Solo
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Pulse (Word)
open Queue (panel)
open TrackFlag.Walk (epoch edge within reaches growth cover)
open TrackFlag.Walk.Feed (date valid wins snapshot winning)
open Single (Begins)
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {p : CTS.Program} {u : Nat} {x : Row}

theorem atRay {r : Int} {t : Nat} (h : path p t=r+↑t) (x : Row) :
    view p x t=frame x t r := by rw [view,h];rfl

theorem license (h : Single.mark (view p x) u) :
    ∃t,u-1≤t ∧ t≤u+2 ∧ holds p t := by
  obtain ⟨l,a,b,c,d,e⟩ := h
  apply Classical.byContradiction
  intro z
  let r := path p (u-2)-↑(u-2:Nat)
  have m (i : Nat) (j : u-2≤i) (k : i≤u+2) : path p i=r+↑i := by
    induction j with
    | refl => unfold r;omega
    | @step i y ih =>
      have g : u-2≤i := y
      have f : ¬holds p (i+1) := fun s => z ⟨_,by omega,by omega,s⟩
      rw [holds,Nat.add_sub_cancel] at f
      have := speed p i
      have := ih (by omega)
      change path p (i+1)=r+↑(i+1:Nat)
      omega
  have v (i : Nat) (q : i≤4) : view p x (u-2+i)=frame x (u-2+i) r :=
    atRay (m _ (by omega) (by omega)) _
  apply Single.steady x (u-2) r
  · exact (v 0 (by decide)).symm.trans a
  · rwa [←v 1 (by decide),show u-2+1=u-1 by omega]
  · rwa [←v 2 (by decide),show u-2+2=u by omega]
  · rwa [←v 3 (by decide),show u-2+3=u+1 by omega]
  rwa [←v 4 (by decide),show u-2+4=u+2 by omega]

theorem near (h : Single.mark (view p x) u) :
    ∃e,(valid p e ∧ date p e-5≤u ∧ u≤date p e-2) ∨
      (finish p e≤u ∧ u≤finish p e+22) := by
  obtain ⟨t,l,b,g⟩ := license h
  have a := h.1
  refine ⟨epoch p t,?_⟩
  have f := room p (epoch p t)
  rcases paused (by omega) g rfl with ⟨k,d⟩|k
  · exact .inl ⟨k,by omega,by omega⟩
  exact .inr (by omega)

end Rule30.TrackPairRead.Solo
