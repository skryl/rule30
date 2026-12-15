import Rule30.CompassBellApertureSevenFlareLiteral

/-!
The ordinary CTS and physical run correspond on every tick.
The start and end of the scanner epoch are actual binary times.
The entire interval contains a mark exactly when the arriving
physical row fires the stationary six-site alarm.
-/
namespace Rule30.Watched.Control.Seven.Edge.Flare
open Well (Config Fires scanner)
open Quay (Leg Linked)
open Harbor (detector)

variable {d : Quay.Driver} {σ : Quay.Processor d} {a z : Config σ}

private theorem join (a : Config σ) (i j : Nat) :
    iterateSource CTS.next (iterateSource CTS.next a i) j=
      iterateSource CTS.next a (i+j) := by
  induction i generalizing a with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add];exact ih _

theorem timed {t : Nat} {bit : Bool}
    (h : Leg σ (if t%15=12 then some (bit,false) else none) a z) :
    let y := iterateSource CTS.next a
    ∃ n,0<n ∧ y n=z ∧
      ((∃ i<n,(scanner σ).Mark (y i)) ↔ t%15=12 ∧ bit=true) ∧
      (t%15=12 → ∃ i<n,Fires σ bit (y i) ∧
        ∀ j<n,(scanner σ).Mark (y j) → j=i) := by
  obtain ⟨d,u,p,l,h⟩ := h
  dsimp only
  by_cases r : t%15=12
  · rw [if_pos r] at h
    obtain ⟨e,v,f,g,w,k⟩ := h
    have q := l.add g
    change (scanner σ).Clear (CTS.next v) f z at k
    have o : iterateSource CTS.next a (d+e)=v := q.arrive 0
    have s (j : Nat) (m : j<d+e+(f+1)) (b : (scanner σ).Mark (iterateSource CTS.next a j)) :
        j=d+e := by
      obtain ⟨i,c⟩ := q.shrink b
      apply Classical.byContradiction
      intro n
      rw [show j-(d+e)=j-(d+e+1)+1 by omega] at c
      exact k.avoid (m:=j-(d+e+1)) (by omega) c
    refine ⟨d+e+(f+1),by omega,?_,⟨?_,?_⟩,fun _ => ⟨d+e,by omega,by rw [o];exact w,s⟩⟩
    · rw [q.arrive]
      exact k.arrive 0
    · rintro ⟨j,m,b⟩
      rw [s _ m b,o] at b
      exact ⟨r,w.mark.mp b⟩
    exact fun l => ⟨d+e,by omega,by rw [o];exact w.mark.mpr l.2⟩
  rw [if_neg r] at h
  obtain ⟨e,k⟩ := h
  have q := l.add k
  exact ⟨d+e,by omega,q.arrive 0,iff_of_false
    (by rintro ⟨i,m,b⟩; exact q.avoid m b) (fun g => r g.1),fun l => False.elim (r l)⟩

variable (m : Nat) (b : Bool)

theorem onClock (t : Nat) :
    let s := Fuse.preload m b
    run s t 0=(track m b).pulse t ∧
      (detector.fires (run s (t+1)) ↔ t%15=12 ∧ run s (t+1) 3=true) := by
  have q (i : Nat) :=
    ordinary m b (i/15) (i%15) (by omega)
  have k (i : Nat) :
      run (Fuse.preload m b) i 0=(track m b).pulse i ∧
      (detector.fires (run (Fuse.preload m b) i) ↔
        i%15=13 ∧ Harbor.out (Fuse.preload m b) (i/15)=true) := by
    have z := q i
    dsimp only at z
    rw [normal (v:=Spring.unedited) (fun _ _ => rfl),show 15*(i/15)+i%15=i by omega,
      Harbor.observed,Harbor.normal,Harbor.probe,←run_add] at z
    exact z
  refine ⟨(k _).1,(k _).2.trans ?_⟩
  by_cases u : t%15=12
  · rw [Harbor.out,show Harbor.due ((t+1)/15)=t+1 by unfold Harbor.due;omega]
    simp [u,show (t+1)%15=13 by omega]
  simp [u,show (t+1)%15≠13 by omega]

abbrev trace := iterateSource CTS.next (source m b)
abbrev row (t : Nat) := run (Fuse.preload m b) t
abbrev Frame (t i : Nat) := Linked machine (track m b) t (row m b t) (trace m b i)

theorem generatedEpoch {t i j : Nat} {a : Bool} (h : Frame m b t i)
    (g : Fires machine a (trace m b (i+j))) :
    2^t≤(trace m b i).tape.length ∧ (trace m b i).tape.length≤j := by
  unfold trace at g
  rw [←join,←Well.playNext _ (fun _ => 0)] at g
  obtain ⟨x,_,k,r,n,p,l,_,_,_,e⟩ := h
  unfold trace at e ⊢
  rw [e] at g ⊢
  exact ⟨Nat.le_trans (Nat.pow_le_pow_right (by decide) l)
    (Well.initialLength machine _ _ _ _),Well.produced (Well.unused _ _ _ _ _) g⟩

def Span (t i j : Nat) :=
  i<j ∧ Frame m b (t+1) j ∧
  ((∃ r,i≤r ∧ r<j ∧ (scanner machine).Mark (trace m b r)) ↔
    detector.fires (row m b (t+1))) ∧
  (t%15=12 → ∃ r,i+(trace m b i).tape.length≤r ∧ i+2^t≤r ∧ r<j ∧
    Fires machine (row m b (t+1) 3) (trace m b r) ∧
    ∀ k,i≤k → k<j → (scanner machine).Mark (trace m b k) → k=r)

theorem tick {t i : Nat} (h : Frame m b t i) : ∃ j,Span m b t i j := by
  obtain ⟨c,d,w⟩ := h.leg (onClock m b t).1 false
  rw [Bool.and_false,Spring.replace,if_neg (by decide)] at w
  obtain ⟨n,l,u,r,p⟩ := timed d
  have y (j : Nat) : iterateSource CTS.next (trace m b i) j=trace m b (i+j) := join _ _ _
  simp only [y] at u r p
  refine ⟨i+n,by omega,by rw [←u] at w;exact w,
    Iff.trans ?_ (r.trans (onClock m b t).2.symm),?_⟩
  · constructor
    · rintro ⟨k,g,f,q⟩
      exact ⟨k-i,by omega,by rw [Nat.add_sub_of_le g];exact q⟩
    rintro ⟨k,g,q⟩
    exact ⟨i+k,by omega,by omega,q⟩
  intro f
  obtain ⟨j,l,g,v⟩ := p f
  obtain ⟨l0,g0⟩ := generatedEpoch m b h g
  refine ⟨i+j,by omega,by omega,by omega,g,?_⟩
  intro k x z a
  have := v (k-i) (by omega) (by rw [Nat.add_sub_of_le x];exact a)
  omega

theorem everyTick : ∃ h : Nat → Nat,h 0=0 ∧
    (∀ t,Frame m b t (h t)) ∧ ∀ t,Span m b t (h t) (h (t+1)) := by
  let state (t : Nat) := {i // Frame m b t i}
  let start : state 0 := ⟨0,Quay.start (placed m b)⟩
  have f (t : Nat) (a : state t) : ∃ z : state (t+1),Span m b t a.val z.val := by
    obtain ⟨j,e⟩ := tick m b a.property
    exact ⟨⟨j,e.2.1⟩,e⟩
  let path := Nat.rec (motive:=state) start (fun t a => Classical.choose (f t a))
  exact ⟨fun t => (path t).val,congrArg (fun y : state 0 => y.val) (show path 0=start by rfl),fun t => (path t).property,
    fun t => Classical.choose_spec (f t (path t))⟩

end Rule30.Watched.Control.Seven.Edge.Flare
