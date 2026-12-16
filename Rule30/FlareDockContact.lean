import Rule30.FlareDockRead

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

variable {m j k : Nat} {x : Row} {p : Int} {c d : Cfg}

/-- One row suffices for both read taps. -/
theorem localLook (x : Row) (p : Int) :
    look x p=localRule (x (p+106)) (x (p+107)) (x (p+108)) := by
  change localRule (x (p+107-1)) (x (p+107)) (x (p+107+1))=_
  rw [show p+107-1=p+106 by omega,show p+107+1=p+108 by omega]

/-- The command number can differ. Equal physical row and port
still force equal source tape and instruction. -/
theorem Track.unambiguous (a : Track c x j p) (b : Track d x k p) : c=d := by
  obtain ⟨r,h,e⟩ := a.recover
  obtain ⟨s,g,f⟩ := b.recover
  rcases Nat.lt_trichotomy r s with l|rfl|l
  · exact False.elim (g.2 r l h.1)
  · exact e.trans f.symm
  exact False.elim (h.2 s l g.1)

theorem Track.now (a : Track c x j p) : CTS.halted c ↔ x 21=true := by
  obtain ⟨m,v,h,b,rfl,rfl,_⟩ := a
  have y := profile m j v b
  by_cases z : rank m v j=0
  · cases v
    · simp [rank,slot] at z
    have e : j=slot m := by simp only [rank,if_true] at z;have := b rfl;omega
    have q := y.value
    rw [z] at q
    subst j
    exact iff_of_true (exactEmpty h).1 q
  have r := (y.before 1 (by omega)).1
  have u : run (launch m v) (tickAt j) 21=false := r
  rw [u]
  apply iff_of_false _ (by decide)
  apply alive h v
  intro e
  subst v
  simp only [rank,if_true] at z
  omega

/-- Veto at any generated head on the inbound leg, or at the
empty port itself. The diagnostic retains the entire earlier trace. -/
theorem eachVeto (l : turn m≤j) (u : j≤slot m) :
    let a := launch m true
    let q := port a j
    let b := Copy.flip (bank m true j) q
    bank m true j q=true ∧ b q=false ∧
    (∀ i,b i≠bank m true j i ↔ i=q) ∧
    (∀ t, ¬double (Mill.splice (trace a 2) (trace b 2) (tickAt j)) t) := by
  dsimp only
  rw [returnAt _ _ l u]
  have e := (pulseProfile u).value
  refine ⟨e,?_,?_,suppress (high m) (by unfold turn at l;omega : 0<j) u⟩
  · rw [Copy.flip,if_pos rfl,e];rfl
  intro i
  rw [Copy.flip];split <;> simp_all

theorem firstGenerated (h : 0<m) :
    let q := port (launch m true) (turn m)
    state m true (turn m)=other (pairs m) ∧
      (state m true (turn m)).tape.head?=some false ∧
      bank m true (turn m) q=true ∧
      port (launch m true) (turn m+1)=q-286 := by
  have u : turn m≤slot m := by unfold turn slot;omega
  have a := (eachVeto (m:=m) (Nat.le_refl _) u).1
  refine ⟨generated m,?_,a,?_⟩
  · rw [generated,show pairs m=false::true::pairs (m-1) by
        simpa [Nat.sub_add_cancel h] using pair (m-1)]
    rfl
  rw [port,step,visit,show run (launch m true) (tickAt (turn m))
      (port (launch m true) (turn m))=true from a,Bool.true_or,if_pos rfl]

/-- The same one-cell diagnostic also disables the four-site lamp. -/
theorem eachLamp (l : turn m≤j) (u : j≤slot m) (t : Nat) :
    let a := launch m true
    let q := port a j
    let b := Copy.flip (bank m true j) q
    ¬Prefix.alarm.fires
      (if t<tickAt j then run a t else run b (t-tickAt j)) := by
  dsimp only
  split
  · apply (lights m).2;unfold tickAt at *;omega
  rw [returnAt m j l u,Prefix.fires]
  have e : Base (run (interceptEdit (launch m true) (slot m) j) (t-tickAt j)) 2
      (40+39*↑(tickAt j+(t-tickAt j))) := by
    intro i h
    rw [restore (high m) (by unfold turn at l;omega) u _ (by unfold delta;omega)]
    exact same (by omega)
  exact e.quiet (by decide) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
