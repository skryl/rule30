import Rule30.TrackFlagClusterResult

/-! A raw one-bit marker cannot occur outside the retimed
pause clusters. Every possible marker lies wholly inside an
old epoch translated by its own Queue period. -/
namespace Rule30.TrackPairRead.Slice
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open TrackFlag.Glide (P pos)
open TrackFlag.Walk (edge epoch within)
open TrackFlag.Walk.Feed (date)
open TrackFlag.Slate.Shift (strobe)
open Cluster (clock origin input path)
open Solo (finish)
open Single (mark)
set_option Elab.async false
set_option maxHeartbeats 2000000

abbrev shift (p : CTS.Program) (m e : Nat) := origin (P p) m e
def trace (p : CTS.Program) (w : Word) (m : Nat) :=
  input (strobe p) m ((Queue.code p).row w)
def old (p : CTS.Program) (w : Word) := Solo.view p ((Queue.code p).row w)

variable {p : CTS.Program} {m u e t : Nat} {w : Word}

theorem sample (w : Word) (m : Nat) (d : 0<e) (l : edge p e≤t) (k : t<edge p (e+1)) :
    trace p w m (shift p m e+t)=old p w t := by
  have a := (within p e t).mpr ⟨.inr l,k⟩
  have h := Cluster.observed p w m (t:=t) (by omega)
  dsimp only [Cluster.replay,Cluster.liftTime,Solo.input] at h
  rw [a,Solo.addressCorrect] at h
  exact h

theorem matching (w : Word) (m : Nat) (d : 0<e) (l : edge p e+2≤u)
    (h : u+2<edge p (e+1)) :
    mark (trace p w m) (shift p m e+u) ↔ mark (old p w) u := by
  rw [mark,mark,show shift p m e+u-2=shift p m e+(u-2) by omega,
    show shift p m e+u-1=shift p m e+(u-1) by omega,
    Nat.add_assoc,Nat.add_assoc]
  simp only [show 2≤shift p m e+u by omega,show 2≤u by omega,true_and]
  rw [sample w m d (by omega) (by omega),sample w m d (by omega) (by omega),
    sample w m d (by omega) (by omega),sample w m d (by omega) (by omega),
    sample w m d (by omega) (by omega)]

theorem pause (h : mark (trace p w m) u) :
    ∃t,u-2≤t ∧ t<u+2 ∧ path p m (t+1)=path p m t := by
  obtain ⟨l,a,b,c,d,e⟩ := h
  apply Classical.byContradiction
  intro z
  let r := path p m (u-2)-↑(u-2:Nat)
  have y (i : Nat) (j : u-2≤i) (k : i≤u+2) : path p m i=r+↑i := by
    induction j with
    | refl => unfold r;omega
    | @step i y ih =>
      have g : u-2≤i := y
      have f : path p m (i+1)≠path p m i := fun s => z ⟨i,g,by omega,s⟩
      have := (Cluster.speed p m i).resolve_left f
      have := ih (by omega)
      change path p m (i+1)=r+↑(i+1:Nat)
      omega
  let x := (Queue.code p).row w
  have v (i : Nat) (q : i≤4) : trace p w m (u-2+i)=frame x (u-2+i) r := by
    rw [trace,input,Cluster.correct,y _ (by omega) (by omega)]
    rfl
  apply Single.steady x (u-2) r
  · exact (v 0 (by decide)).symm.trans a
  · rwa [←v 1 (by decide),show u-2+1=u-1 by omega]
  · rwa [←v 2 (by decide),show u-2+2=u by omega]
  · rwa [←v 3 (by decide),show u-2+3=u+1 by omega]
  rwa [←v 4 (by decide),show u-2+4=u+2 by omega]

theorem bounded (h : path p m (t+1)=path p m t) :
    ∃e,0<e ∧ shift p m e+date p e-4≤t ∧ t<shift p m e+finish p e+21 := by
  let e := clock (P p) m t
  have g : 0<e := Cluster.positive ..
  have a := Solo.room p e
  have b := Solo.room p (e+1)
  have s := Cluster.step (pos p) m g
  have u := Cluster.enough p e
  dsimp only [path,Cluster.level] at h
  rcases Cluster.tick (pos p) m t with d|⟨d,k⟩
  · rw [d] at h
    refine ⟨e,g,?_,?_⟩
    · by_cases y : shift p m e+date p e-4≤t
      · exact y
      change (↑(t+1:Nat):Int)-2-↑(Solo.amount p e (t+1-shift p m e))=
        ↑t-2-↑(Solo.amount p e (t-shift p m e)) at h
      rw [Solo.early (by omega),Solo.early (by omega)] at h;omega
    by_cases y : t<shift p m e+finish p e+21
    · exact y
    change (↑(t+1:Nat):Int)-2-↑(Solo.amount p e (t+1-shift p m e))=
      ↑t-2-↑(Solo.amount p e (t-shift p m e)) at h
    rw [Solo.late (by omega),Solo.late (by omega)] at h;omega
  rw [d] at h
  change t+1=origin (P p) m (e+1) at k
  change (↑(t+1:Nat):Int)-2-↑(Solo.amount p (e+1) (t+1-origin (P p) m (e+1)))=
    ↑t-2-↑(Solo.amount p e (t-origin (P p) m e)) at h
  rw [Solo.early (by omega),Solo.late (by omega)] at h;omega

theorem opening (h : mark (trace p w m) u) :
    ∃e j,0<e ∧ u=shift p m e+j ∧ edge p e+2≤j ∧ j≤finish p e+22 := by
  obtain ⟨t,l,y,k⟩ := pause h
  obtain ⟨e,g,b,q⟩ := bounded k
  have r := Solo.room p e
  exact ⟨e,u-shift p m e,g,by omega,by omega,by omega⟩

end Rule30.TrackPairRead.Slice
