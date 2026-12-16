import Rule30.TagRelayApexRescue
import Rule30.TagRelayApexLossDetect
import Rule30.HiddenTileHollyApexEyeAlarm

/-! A launch clock robust to the two possible clears. On damaged
signals add the first sample to the four synchronization highs of
Eye. Then extend the clock by as many long probes as needed. -/
namespace Rule30.TagRelay.Apex.Rescue
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Fixed (tone baseline)
open Loss (missed)
set_option maxRecDepth 8000
set_option maxHeartbeats 40000000
set_option Elab.async false

def sync (s : Nat → Bool) (t : Nat) := s t && Eye.sync s t

def start (j : Nat) :=
  j=0 ∨ j=19 ∨ j=424 ∨ j=515 ∨ j=617 ∨ j=1017 ∨ j=1418 ∨ j=1819 ∨ j=2219

def clock (m : Nat) (v : Nat → Row) (t : Nat) :=
  ∀j,start j ∨ (∃k,k<m ∧ j=2109+Beacon.Long.probe k) → v (t+j) sensor=true

variable {i : Nibble} {e : Bool} {base m s t d L : Nat} {v : Nat → Row}

private theorem plain (t : Nat) (l : 0<t) : Eye.sync baseline t=false := by
  have r : baseline=tone (Eye.phase true) := by
    funext j
    rw [tone,if_neg (fun h => (by decide : Eye.phase true≠5) h.1)]
  rw [r]
  exact Eye.unique true t l

private theorem damaged (t : Nat) (l : 0<t) : sync missed t=false := by
  by_cases q : 1449≤t ∧ t≤2161
  · have u : ∀j : Fin 713,sync missed (1449+j.val)=false := by decide +kernel
    have a := u ⟨t-1449,by omega⟩
    dsimp only at a
    rwa [show 1449+(t-1449)=t by omega] at a
  have h (j : Nat) (b : j≤617) : missed (t+j)=baseline (t+j) := by
    rw [missed,if_neg (by omega)]
  have r : Eye.sync missed t=Eye.sync baseline t := by
    rw [Eye.sync,Eye.sync,h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide)]
  rw [sync,r,plain t l,Bool.and_false]

theorem unique (i : Nibble) (e : Bool) (t : Nat) (l : 0<t) :
    sync (fun r => if i=5 ∧ e=true then missed r else tone i r) t=false := by
  by_cases a : i=5
  · subst i
    cases e
    · have z : Eye.sync (tone 5) t=false := Eye.unique false _ l
      simp [sync,z]
    simpa using damaged t l
  have h : (fun r => if i=5 ∧ e=true then missed r else tone i r)=baseline := by
    funext r
    simp [tone,a]
  rw [h,sync,plain t l,Bool.and_false]

theorem quiet
    (h : ∀r,r≤d → v (base+r) sensor=(if i=5 ∧ e=true then missed r else tone i r))
    (l : 423≤d) (j : Nat) (a : 22≤j) (b : j≤423) : v (base+j) sensor=false := by
  have u : ∀r : Fin 424,22≤r.val → baseline r.val=false := by decide +kernel
  rw [h _ (by omega)]
  split
  · rw [missed,if_neg (by omega)]
    exact u ⟨j,by omega⟩ a
  rw [tone,if_neg (by omega)]
  exact u ⟨j,by omega⟩ a

private theorem cover (s : Nat) (a : 1≤s) (b : s≤2109+395*m) :
    ∃j,(start j ∨ ∃k,k<m ∧ j=2109+Beacon.Long.probe k) ∧ s+22≤j ∧ j≤s+423 := by
  by_cases c : 2109<s
  · obtain ⟨k,q,l,u⟩ := Beacon.Long.cover (m:=m) (s-2109) (by omega) (by omega)
    exact ⟨_,Or.inr ⟨k,q,rfl⟩,by omega,by omega⟩
  by_cases u : s≤402
  · exact ⟨424,Or.inl (by unfold start;omega),by omega,by omega⟩
  by_cases u : s≤493
  · exact ⟨515,Or.inl (by unfold start;omega),by omega,by omega⟩
  by_cases u : s≤595
  · exact ⟨617,Or.inl (by unfold start;omega),by omega,by omega⟩
  by_cases u : s≤995
  · exact ⟨1017,Or.inl (by unfold start;omega),by omega,by omega⟩
  by_cases u : s≤1396
  · exact ⟨1418,Or.inl (by unfold start;omega),by omega,by omega⟩
  by_cases u : s≤1797
  · exact ⟨1819,Or.inl (by unfold start;omega),by omega,by omega⟩
  exact ⟨2219,Or.inl (by unfold start;omega),by omega,by omega⟩

theorem aligned (a : 2109+Beacon.Long.length m≤d+1) (b : 2219≤d) (c : L+616≤d+2109+395*m)
    (h : ∀r,r≤d → v (base+r) sensor=(if i=5 ∧ e=true then missed r else tone i r))
    (z : ∀j,22≤j → j≤423 → v (base+L+j) sensor=false) (u : t<L) :
    clock m v (base+t) ↔ t=0 := by
  constructor
  · intro g
    by_cases q : t=0
    · exact q
    exfalso
    by_cases l : t+617≤d
    · have w (j : Nat) (r : j≤617) (p : start j) :
          (if i=5 ∧ e=true then missed (t+j) else tone i (t+j))=true := by
        have f := g j (Or.inl p)
        rwa [Nat.add_assoc,h _ (by omega)] at f
      have k := unique i e t (by omega)
      simp only [sync,Eye.sync,w 19 (by decide) (by unfold start;omega),
        w 424 (by decide) (by unfold start;omega),w 515 (by decide) (by unfold start;omega),
        w 617 (by decide) (by unfold start;omega),Bool.and_true] at k
      have r := w 0 (by decide) (by unfold start;omega)
      rw [Nat.add_zero] at r
      rw [r] at k
      contradiction
    obtain ⟨j,f,q,r⟩ := cover (m:=m) (L-t) (by omega) (by omega)
    have w := g j f
    rw [show base+t+j=base+L+(t+j-L) by omega,z _ (by omega) (by omega)] at w
    contradiction
  rintro rfl j (p|⟨k,l,rfl⟩)
  · have r : missed j=baseline j := by rw [missed,if_neg (by unfold start at p;omega)]
    have f : tone i j=baseline j := by rw [tone,if_neg (by unfold start at p;omega)]
    rw [Nat.add_zero,h _ (by unfold start at p;omega),r,f,ite_self]
    rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have w := Beacon.Long.high k
  have q : missed (2109+Beacon.Long.probe k)=baseline (2109+Beacon.Long.probe k) :=
    by rw [missed,if_neg (by omega)]
  have f : tone i (2109+Beacon.Long.probe k)=baseline (2109+Beacon.Long.probe k) :=
    by rw [tone,if_neg (by omega)]
  rw [Nat.add_zero,h _ (by unfold Beacon.Long.length at a;omega),q,f,ite_self]
  have r := w.2.2
  rwa [Beacon.word,tone,if_neg (by omega)] at r

end Rule30.TagRelay.Apex.Rescue
