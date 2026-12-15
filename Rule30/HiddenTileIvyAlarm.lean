import Rule30.HiddenTileIvySite

/-! The stationary raw reader and the fixed vertical detector
continue without a last turn. On the XOR orbit a veto changes
infinitely many detector outcomes. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot older)
open Twig (Feed Rules compile state Strike rhythm Raw input)

variable {x : Row} {i : Slot} {f : Feed} {k d j : Nat}

theorem Ready.raw (g : Ready x f i) (k : Nat) :
    Raw (aperture x k) (older (state f 0 i k)) := Aligned.sample g k

theorem Ready.read (g : Ready x f i) (k : Nat) :
    occupied x k ↔ older (state f 0 i k)=true := Aligned.occupied g k

theorem Ready.chain {r : Rules} (g : Ready x (compile r) i) (k : Nat) :
    Raw (aperture x (k+2)) (r (k+1) (sampleAt x (k+1)) (sampleAt x k)) := by
  have h := Aligned.feedback g k
  rw [Nat.zero_add] at h
  exact h

theorem Ready.column (g : Ready x f i) (k : Nat) :
    run x (194945*k+24483) 0=sampleAt x k := by
  rw [←trace]
  exact Aligned.pulse g k

theorem Ready.atDate (g : Ready x f i) (k : Nat) :
    Ivy.fires (run x) 0 (anchor k+18) ↔ older (state f 0 i k)=true := by
  rw [g.fires]
  constructor
  · rintro ⟨u,h,c⟩
    rw [show k=u by unfold anchor period at h;omega]
    exact (g.read _).mp c
  intro h
  exact ⟨k,rfl,(g.read k).mpr h⟩

theorem Ready.newDate (g : Ready x f i) (a : occupied x k) (s : Strike d j) (u : Nat) :
    Ivy.fires (veto x k d j) 0 (anchor u+18) ↔ older (updated f 0 i k u)=true := by
  rw [g.changed a s]
  constructor
  · rintro ⟨v,h,c⟩
    rwa [show u=v by unfold anchor period at h;omega]
  exact fun c => ⟨u,rfl,c⟩

theorem Ready.influence (g : Ready x rhythm i) (a : occupied x k) (s : Strike d j) (m : Nat) :
    let t := anchor (k+1+m)+18
    (Ivy.fires (run x) 0 t ↔ Ivy.fires (veto x k d j) 0 t) ↔ m%3=1 := by
  dsimp only
  rw [g.atDate,g.newDate a s,updated.after,Nat.zero_add]
  have h := Twig.difference i k m ((g.read k).mp a)
  unfold Twig.modified at h
  cases u : older (state rhythm 0 i (k+1+m)) <;>
    cases v : older (state rhythm (k+1) (Twig.reset rhythm 0 i k) m) <;>
      simp [u,v] at h ⊢ <;> omega

theorem forever :
    ∃e : Encoding,
      (∀w,Ready (e.row w) rhythm (input w)) ∧
      (∀w t,Ivy.fires (run (e.row w)) 0 t ↔ ∃k,t=anchor k+18 ∧ occupied (e.row w) k) ∧
      (∀k,occupied (e.row [true,false]) k ↔ k%3≠2) ∧
      ∀w k d j,occupied (e.row w) k → Strike d j → ∀m,
        let t := anchor (k+1+m)+18
        (Ivy.fires (run (e.row w)) 0 t ↔ Ivy.fires (veto (e.row w) k d j) 0 t) ↔ m%3=1 := by
  obtain ⟨e,g⟩ := stationary (f:=rhythm) (n:=0) (p:=1) Twig.rhythm.fixed
  refine ⟨e,g,fun w => (g w).fires,?_,fun w _ _ _ => (g w).influence⟩
  intro k
  rw [(g _).read,show input [true,false]=Willow.pair true false by rfl,Twig.pattern]
  simp

end Rule30.HiddenTile.Ivy
