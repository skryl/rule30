import Rule30.DoubleRelayBobbinTrackPulseGapDrive

/-! A fixed single-column temporal word, followed immediately by
a nonlinear gate value on the same column. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Plan
set_option Elab.async false

def mark (X : Nat → Row) (t : Nat) :=
  X t 2=true ∧ X (t+1) 2=true ∧ X (t+2) 2=false

def data (x : Row) := x 3 && (x 4 || x 5)

variable {p : Plan} {X : Nat → Row} {x : Row} {t : Nat}

theorem Follows.sense (f : p.Follows X) (t : Nat) :
    mark X t ↔ X t 0=false ∧ Idle (X t) := by
  rw [mark,show t+2=t+1+1 by omega,f.lower (t+1) 2 (by decide)]
  change X t 2=true ∧ X (t+1) 2=true ∧
    localRule (X (t+1) 1) (X (t+1) 2) (X (t+1) 3)=false ↔ _
  rw [f.lower t 1 (by decide),f.lower t 2 (by decide)]
  change (X t 2=true ∧ localRule (X t 1) (X t 2) (X t 3)=true ∧
    localRule (localRule (X t 0) (X t 1) (X t 2))
      (localRule (X t 1) (X t 2) (X t 3)) (X (t+1) 3)=false) ↔
    X t 0=false ∧ X t 1=false ∧ X t 2=true
  generalize X t 0=a, X t 1=b, X t 2=c, X t 3=d, X (t+1) 3=e
  revert a b c d e
  decide +kernel

theorem Follows.announcement (f : p.Follows X) (g : p.Installed (X 0)) (t : Nat) :
    mark X t ↔ p.ask t=true ∨
      ∃s,p.pair=true ∧ p.ask s=true ∧ t=s+8 ∧ X (s+8) 2=true := by
  rw [f.sense,(f.actual g t).center,fire]
  constructor
  · rintro ⟨a|⟨j,b,a,rfl⟩,e⟩
    · exact Or.inl a
    · exact Or.inr ⟨j,b,a,rfl,e.2⟩
  rintro (a|⟨j,b,a,rfl,e⟩)
  · exact ⟨Or.inl a,f.primary g a⟩
  exact ⟨Or.inr ⟨j,b,a,rfl⟩,
    f.opened g a (fun i _ => (f.actual g i).center),e⟩

theorem Follows.word (f : p.Follows X) (g : p.Installed (X 0))
    (u : p.pair=false) (t : Nat) : mark X t ↔ p.ask t=true := by
  simp [f.announcement g t,u]

theorem Follows.latch (f : p.Follows X) (g : p.Installed (X 0)) (a : p.ask t=true) :
    X (t+2) 1=false ∧ X (t+2) 2=false := by
  apply f.gate (f.primary g a)
  · exact (f.actual g t).center.trans (low a)
  exact (f.actual g _).center.trans (high a (by omega) (by omega) (by omega))

theorem Follows.pin (f : p.Follows X) (g : p.Installed (X 0)) (a : p.ask t=true) :
    X (t+3) 2=X (t+2) 3 := by
  obtain ⟨u,v⟩ := f.latch g a
  rw [show t+3=t+2+1 by omega,f.lower (t+2) 2 (by decide)]
  change localRule (X (t+2) 1) (X (t+2) 2) (X (t+2) 3)=_
  rw [u,v]
  cases X (t+2) 3 <;> rfl

theorem Follows.compute (f : p.Follows X) (g : p.Installed (X 0)) (a : p.ask t=true) :
    step (X (t+1)) 3=data (X t) := by
  have z := f.near t (free a (by omega) (by omega) (by omega) (by omega))
  change localRule (X (t+1) 2) (X (t+1) 3) (X (t+1) 4)=_
  rw [z 2 (by decide),z 3 (by decide),z 4 (by decide)]
  change localRule (localRule (X t 1) (X t 2) (X t 3))
    (localRule (X t 2) (X t 3) (X t 4))
    (localRule (X t 3) (X t 4) (X t 5))=(X t 3 && (X t 4 || X t 5))
  rw [(f.primary g a).1,(f.primary g a).2]
  generalize X t 3=c, X t 4=d, X t 5=e
  revert c d e
  decide +kernel

theorem gate (g : p.Installed x) (a : p.ask t=true) :
    mark (run x) t ∧ run x (t+2) 3=data (run x t) ∧ run x (t+3) 2=data (run x t) := by
  have h := ordinary p x
  have c : run x (t+2) 3=data (run x t) := h.compute g a
  exact ⟨(h.announcement g t).mpr (Or.inl a),c,(h.pin g a).trans c⟩

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Plan
