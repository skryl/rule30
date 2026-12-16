import Rule30.PentaInputRail

/-! The only modification to the receiving Rule 30 evolution is
an OR on site 179 with the last wire bit. No latch or clock. -/
namespace Rule30.Penta.Slant.Difference.Input.Rail
set_option Elab.async false

def driven (z : Rail) : Film
  | 0 => ground 0
  | t+1 => fun i =>
    (decide (i=179) && arrivals z (t+1)) || step (driven z t) i

variable {l : Line} {k j t : Nat} {a : Bits} {z : Rail}

theorem outside (z : Rail) (t : Nat) (i : Int) (e : i≠179) :
    driven z (t+1) i=step (driven z t) i := by
  simp [driven,e]

theorem idle (z : Rail) {t : Nat} (e : arrivals z (t+1)=false) :
    driven z (t+1)=step (driven z t) := by
  simp [driven,e]

theorem unchanged (z : Rail) {t : Nat} (e : ∀u≤t,arrivals z u=false) :
    driven z t=ground t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [idle _ (e _ (Nat.le_refl _)),ih (fun u b => e _ (by omega)),grounds]

theorem sync (l : Line) (k : Nat) : Aligned (arrive l k) 16 := stationary.lock _

theorem Taps.clear (h : Taps l a z) (f : firstHigh a k)
    (e : t<arrive l k) : arrivals z t=false := by
  cases b : arrivals z t
  · rfl
  obtain ⟨j,w,rfl⟩ := (h.fresh t).mp b
  have q : j<k := by
    by_cases v : k<j
    · have := gap l v;omega
    by_cases v : k=j
    · subst j;omega
    omega
  rw [f.2 _ q] at w;contradiction

theorem Taps.before (h : Taps l a z) (f : firstHigh a k)
    (e : t<arrive l k) : driven z t=ground t :=
  unchanged _ (fun _ b => h.clear f (Nat.lt_of_le_of_lt b e))

theorem Taps.ready (h : Taps l a z) (f : firstHigh a k) :
    driven z (arrive l k)=shot 16 := by
  have a := (sync l k).high
  obtain ⟨u,e⟩ : ∃u,arrive l k=u+1 := by
    exact ⟨arrive l k-1,by unfold arrive;omega⟩
  have b := (h.finish k).trans f.1
  rw [e] at a b ⊢
  rw [driven,b,h.before f (by omega),grounds]
  funext i
  have q := congrFun a i
  by_cases g : i=179
  · simpa [g,show port 16=179 by rfl] using q
  simpa [g,show port 16=179 by rfl] using q

theorem Taps.quiet (h : Taps l a z) (k : Nat) (u : Nat) (b : u<441) :
    arrivals z (arrive l k+(u+1))=false := by
  cases e : arrivals z (arrive l k+(u+1))
  · rfl
  obtain ⟨j,_,w⟩ := (h.fresh _).mp e
  by_cases c : j<k
  · have := gap l c;omega
  by_cases v : k<j
  · have := gap l v;omega
  have : j=k := by omega
  subst j;omega

theorem Taps.sent (h : Taps l a z) (f : firstHigh a k) :
    Sent (driven z) (arrive l k) 16 where
  aligned := sync _ _
  prior := fun t e => by rw [h.before f e];rfl
  send := fun i _ => by rw [h.ready f]
  ordinary := by
    intro u i b
    rw [←Nat.add_assoc]
    by_cases g : i=179
    · have p := h.quiet k u (by unfold port anchor at b;omega)
      rw [←Nat.add_assoc] at p
      rw [idle _ p]
    exact outside _ _ _ g

theorem Taps.time (h : Taps l a z) (f : firstHigh a k) :
    firstEnd (driven z) (arrive l k+1224) := by
  rw [show arrive l k+1224=date (arrive l k) 16 by unfold date;omega]
  exact (h.sent f).first

theorem Taps.normal (h : Taps l a z) (v : ¬∃k,a k=true) (t : Nat) :
    driven z t=ground t := by
  apply unchanged
  intro u _
  cases g : arrivals z u
  · rfl
  obtain ⟨k,b,_⟩ := (h.fresh _).mp g
  exact False.elim (v ⟨k,b⟩)

theorem Taps.exact (h : Taps l a z) : alarm (driven z) ↔ ∃k,a k=true := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro v
    exact Input.normal (r:=driven z) (fun t => by rw [h.normal v t];rfl) e
  intro v
  obtain ⟨k,g⟩ := least v
  exact (h.sent g).alarm

end Rule30.Penta.Slant.Difference.Input.Rail
