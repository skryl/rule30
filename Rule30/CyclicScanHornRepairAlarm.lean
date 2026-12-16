import Rule30.CyclicScanHornRepairSample

/-! A fixed horizontal word and a single-column vertical word agree at every tick, including windows crossing a changed emission. They identify precisely the literal flag writes and reject every ordinary, deleted or nicked word. -/
namespace Rule30.CyclicScan.HornRepair
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine hiding yes blank
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key Mode Edit Test
set_option Elab.async false

def Vertical (x : Row) (p : Nat) (s : Test) (t : Nat) :=
  ∀u,u<4096 → picture x p s (t+u) sensor=beat 0 u

def Signal (p : Nat) (s : Test) (t : Nat) :=
  ∃k,t=dateAt k ∧ push p s k=flag

theorem dated (p : Nat) (s : Test) (t : Nat) :
    (∃n,t=anchor n ∧ lights p s n) ↔ Signal p s t := by
  constructor
  · rintro ⟨n,rfl,z,f⟩
    exact ⟨n/7,congrArg anchor (by omega),f⟩
  rintro ⟨k,rfl,f⟩
  exact ⟨7*k+4,rfl,by omega,by rwa [show (7*k+4)/7=k by omega]⟩

variable {x : Row} {p t n : Nat} {s : Test}

theorem excluded (g : Ready x p (sourceBit s)) (h : Vertical x p s t)
    (a : t+486<anchor n) (l : anchor n≤t+4096) : False := by
  let d := period*n+700-t
  obtain ⟨u,v⟩ := Home.Nine.high d
  unfold anchor at a l
  rw [←h _ (by unfold d;omega),
    show t+(d+u.val)=period*n+(700+u.val) by unfold d;omega,silentGap g] at v
  contradiction

theorem vertical (g : Ready x p (sourceBit s)) (t : Nat) :
    Vertical x p s t ↔ Signal p s t := by
  rw [←dated]
  constructor
  · intro h
    have a : 952≤t+486 := by
      apply Decidable.byContradiction;intro q
      exact excluded g h (n:=0) (by unfold anchor;omega) (by unfold anchor;omega)
    let n := (t+486-952)/period
    have z : anchor n≤t+486 ∧ t+486<anchor (n+1) := by unfold n anchor period;omega
    have l : t+587≤anchor n+9500 := by
      apply Decidable.byContradiction;intro b
      exact excluded g h z.2 (by unfold anchor period at *;omega)
    let u := t+486-anchor n
    obtain ⟨i,r,f⟩ := samples (s:=s) g n
    have q := h 486 (by decide)
    have b := h 587 (by decide)
    rw [show beat 0 486=false by decide,show t+486=anchor n+u by unfold u;omega,
      f _ (by unfold u;omega)] at q
    rw [show beat 0 587=true by decide,show t+587=anchor n+(u+101) by unfold u;omega,
      f _ (by unfold u;omega)] at b
    obtain ⟨m,e⟩ := drop _ _ _ q b
    exact ⟨n,by unfold u at e;omega,r.mp m⟩
  rintro ⟨n,rfl,h⟩ u l
  obtain ⟨i,r,f⟩ := samples (s:=s) g n
  rw [f _ (by omega),changed _ _ (r.mpr h)]

theorem beforePatch (p : Nat) (e : Edit) (k : Nat) (h : k<atPop p e) :
    push p (patch e) k=push p (clean true) k := by
  rw [push,revise,if_neg (by omega)]
  cases e
  · rw [mode,if_neg (by rw [atPop] at h;omega)]
    rfl
  rfl

theorem horizontal (g : Ready x p (sourceBit s)) (t : Nat) :
    detector.fires (picture x p s t) ↔ Signal p s t := by
  constructor
  · intro h
    by_cases a : ∃e,s=patch e ∧ t<writeTime (atPop p e)
    · obtain ⟨e,rfl,l⟩ := a
      simp only [picture,if_pos l] at h
      have f : Vertical x p (clean true) t := confirmed (x:=x) (t:=t) h
      obtain ⟨k,rfl,v⟩ := (vertical (s:=clean true) g t).mp f
      exact ⟨k,rfl,(beforePatch p e k (by unfold dateAt anchor writeTime period at l;omega)).trans v⟩
    have d := confirmed (x:=picture x p s t) (t:=0) h
    apply (vertical g t).mp
    intro u l
    rw [uninterrupted x p s t u (by
      intro e w
      left
      exact Nat.le_of_not_lt fun z => a ⟨e,w,z⟩)]
    simpa only [Nat.zero_add] using d u l
  intro f
  obtain ⟨n,rfl,v⟩ := (dated _ _ _).mpr f
  exact flash g n v

theorem literal (g : Ready x p (sourceBit s)) (t : Nat) :
    (detector.fires (picture x p s t) ↔ Vertical x p s t) ∧
    (Vertical x p s t ↔ ∃k,t=dateAt k ∧ pins (picture x p s (writeTime k))=flag) ∧
    (Vertical x p s t ↔ ∃k,t=dateAt k ∧ Burst (payload (picture x p s (writeTime k)))) := by
  rw [horizontal g,vertical g,Signal]
  refine ⟨Iff.rfl,exists_congr ?_,exists_congr ?_⟩
  · intro k
    exact and_congr_right fun _ => (here (s:=s) g k).writes.2.2.1.symm
  intro k
  have a := (here (s:=s) g k).writes
  rw [a.1,a.2.2.2.2]

end Rule30.CyclicScan.HornRepair
