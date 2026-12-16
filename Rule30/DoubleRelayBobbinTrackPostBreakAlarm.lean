import Rule30.DoubleRelayBobbinTrackPostBreakGate

/-! A single high request suffices. The front travels on the pure
stock after the first breach, without any transition to an end station.
The literal word and the four-cell test use no request timestamps. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Breach
open Cable.Ferry (Held)
set_option Elab.async false

variable {m i : Int} {r : Requests}

theorem first (h : Hit r) : ∃k,r (440*k)=true ∧ ∀j,j<k → r (440*j)=false :=
  Beam.first_high (f:=fun k => r (440*k)) h

theorem crossed {f : Nat} (z : r (440*f)=true) (l : ∀j,j<f → r (440*j)=false)
    (m : Int) (k : Nat) :
    (mark (m-3*↑k)).fires (station m r (440*f+11*k)) := by
  cases k with
  | zero =>
    simp only [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.add_zero]
    exact on_wall (start z l m)
  | succ k =>
    rw [show 440*f+11*(k+1)=440*f+11+11*k by omega]
    exact (west m r).literal (by omega) (launched z l m) k (by omega)

theorem literal (m : Int) (r : Requests) (k : Nat) :
    (∃t,(mark (m-3*↑k)).fires (station m r t)) ↔ Hit r := by
  constructor
  · rintro ⟨t,e⟩
    exact Classical.byContradiction fun z => quiet m _ t (by rwa [undisturbed z] at e)
  intro h
  obtain ⟨f,z,l⟩ := first h
  exact ⟨_,crossed z l m k⟩

theorem persistent (l : i≤m-1) (r : Requests) :
    frequent (fun t => gap (station m r t) i) ↔ Hit r := by
  constructor
  · intro g
    obtain ⟨t,_,e⟩ := g 0
    exact Classical.byContradiction fun z => no_gap m i t (by rwa [undisturbed z] at e)
  intro h
  obtain ⟨f,z,p⟩ := first h
  exact (west m r).recurrent (m:=m-3) (by omega) (launched z p m) l

theorem sound (m i : Int) (r : Requests) {t : Nat} (h : gap (station m r t) i) :
    Hit r := Classical.byContradiction fun z =>
  no_gap m i t (by rwa [undisturbed z] at h)

/-- One finite edit, uniform exterior for every distance. -/
def seed (k : Nat) (b : Bool) : Row := fun i =>
  if b ∧ i=↑(120*k:Nat)-1 then false else stock 0 i

theorem held (k : Nat) : Held (seed k true) (↑(120*k:Nat)) := by
  rw [arrive,shift (b:=0) (by omega)]
  exact ⟨fun i l => if_neg (by omega),
    if_pos ⟨rfl,rfl⟩⟩

theorem quiet_seed (k : Nat) : seed k false=stock 0 := by funext i;simp [seed]

theorem automatic (k : Nat) (b : Bool) (i : Int) :
    ((mark 0).eventually (seed k b) ↔ b=true) ∧
    (frequent (fun t => gap (run (seed k b) t) i) ↔ b=true) ∧
    (frequent (beat (seed k b) i) ↔ b=true) := by
  cases b
  · rw [quiet_seed]
    refine ⟨⟨?_,by intro h;contradiction⟩,⟨?_,by intro h;contradiction⟩,⟨?_,by intro h;contradiction⟩⟩
    · rintro ⟨t,e⟩;exact False.elim (quiet _ _ _ e)
    · intro h;obtain ⟨t,_,e⟩ := h 0;exact False.elim (no_gap _ _ _ e)
    intro h;obtain ⟨t,_,e⟩ := h 0;exact False.elim (no_beat _ _ _ e)
  have h := recurrent (held k) i
  simp only [iff_true]
  exact ⟨⟨_,ahead (held k) (40*k) (by omega)⟩,h.2,h.1⟩

theorem deferred (k : Nat) (i : Int) (t : Nat) (l : i+↑t<↑(120*k:Nat)-1) :
    run (seed k true) t i=run (stock 0) t i :=
  light_cone (fun j _ h => if_neg (by omega))

end Rule30.DoubleRelay.Bobbin.Track.Post.Breach
