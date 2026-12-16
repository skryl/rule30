import Rule30.DoubleRelayBobbinTrackPulseGapReset

/-! The inverse western columns actually occur. Strong induction only
uses previously forced control bits to re-establish the listening state. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Plan
set_option Elab.async false

variable {p : Plan} {X : Nat → Row} {s t : Nat}

theorem isolated (a : p.ask t=true) (e : p.ask s=true) :
    s+18≤t ∨ s=t ∨ t+18≤s := by
  by_cases u : s<t
  · exact Or.inl (p.apart _ _ e a u)
  by_cases v : t<s
  · exact Or.inr (Or.inr (p.apart _ _ a e v))
  omega

theorem high (a : p.ask t=true) (u : t≤s+9) (v : s<t+8) (n : s≠t) :
    p.clock s=true := by
  cases e : p.clock s with
  | true => rfl
  | false =>
    rcases fire.mp e with f|⟨i,_,f,g⟩
    · have := isolated a f
      omega
    · have := isolated a f
      omega

theorem free (a : p.ask t=true) (u : t≤s+9) (v : s<t+9)
    (n : s≠t) (m : s≠t+2) : ¬p.port s := by
  rintro (f|⟨i,f,g⟩)
  · have := isolated a f
    omega
  · have := isolated a f
    omega

theorem Follows.still (f : p.Follows X) (w : Idle (X t)) (d : X t 0=true) :
    Idle (X (t+1)) := by
  rw [Idle,f.lower t 1 (by decide),f.lower t 2 (by decide)]
  change localRule (X t 0) (X t 1) (X t 2)=false ∧
    localRule (X t 1) (X t 2) (X t 3)=true
  rw [w.1,w.2,d]
  cases X t 3 <;> exact ⟨rfl,rfl⟩

def History (p : Plan) (X : Nat → Row) (t : Nat) := ∀i,i<t → X i 0=p.clock i

theorem Follows.before (f : p.Follows X) (g : p.Installed (X 0)) (a : p.ask t=true)
    (h : p.History X t) : Idle (X t) := by
  have hi (i : Nat) (l : t≤i+9) (r : i<t) : X i 0=true :=
    (h i r).trans (high a l (by omega) (by omega))
  by_cases z : t<9
  · have claim (i : Nat) (l : i≤t) : Idle (X i) := by
      induction i with
      | zero => exact g.2
      | succ i ih => exact f.still (ih (by omega)) (hi _ (by omega) (by omega))
    exact claim _ (Nat.le_refl _)
  have d := f.reset (j:=t-9)
    (fun i l r => hi i (by omega) (by omega))
    (fun i l r => free a (by omega) (by omega) (by omega) (by omega))
  rwa [Nat.sub_add_cancel (by omega)] at d

theorem Follows.gate (f : p.Follows X) (w : Idle (X t)) (d : X t 0=false)
    (w' : X (t+1) 0=true) : X (t+2) 1=false ∧ X (t+2) 2=false := by
  rw [show t+2=t+1+1 by omega,f.lower _ 1 (by decide),f.lower _ 2 (by decide)]
  have a : X (t+1) 1=true ∧ X (t+1) 2=true := by
    rw [f.lower _ 1 (by decide),f.lower _ 2 (by decide)]
    change localRule (X t 0) (X t 1) (X t 2)=true ∧
      localRule (X t 1) (X t 2) (X t 3)=true
    rw [w.1,w.2,d]
    cases X t 3 <;> exact ⟨rfl,rfl⟩
  change localRule (X (t+1) 0) (X (t+1) 1) (X (t+1) 2)=false ∧
    localRule (X (t+1) 1) (X (t+1) 2) (X (t+1) 3)=false
  rw [a.1,a.2,w']
  cases X (t+1) 3 <;> exact ⟨rfl,rfl⟩

theorem Follows.opened (f : p.Follows X) (g : p.Installed (X 0)) (a : p.ask t=true)
    (h : p.History X (t+8)) : X (t+8) 1=false := by
  have v := f.before g a (fun i l => h i (by omega))
  have l : X t 0=false := (h _ (by omega)).trans (low a)
  have hi (i : Nat) (u : t<i) (r : i<t+8) : X i 0=true :=
    (h _ r).trans (high a (by omega) r (by omega))
  apply f.six (j:=t+2) (f.gate v l (hi _ (by omega) (by omega)))
  · exact fun i u r => hi _ (by omega) (by omega)
  exact fun i u r => free a (by omega) (by omega) (by omega) (by omega)

theorem Follows.actual (f : p.Follows X) (g : p.Installed (X 0)) (t : Nat) :
    p.West (X t) t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero => exact g.1
    | succ t =>
      apply (ih t (by omega)).next _ (f.lower t)
      intro u
      have h : p.History X t := fun i l => (ih i (by omega)).center
      rcases fire.mp u with e|⟨j,_,a,rfl⟩
      · exact (f.before g e h).1
      exact f.opened g a h

theorem Follows.primary (f : p.Follows X) (g : p.Installed (X 0)) (a : p.ask t=true) :
    Idle (X t) :=
  f.before g a fun i _ => (f.actual g i).center

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Plan
