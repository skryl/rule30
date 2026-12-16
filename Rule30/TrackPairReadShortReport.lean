import Rule30.TrackPairReadShortSignal

/-! Consecutive high signals of types marker, A are exactly the
successful trials. In particular no two adjacent trials can together
produce a false report. -/
namespace Rule30.TrackPairRead.Short
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open Serial (slot base live alarm inside)
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {p : CTS.Program} {z v w : Word} {i j t : Nat} {a b : Bool}

theorem near (r : live p z i) (s : live p v j) (u : day p z i a<day p v j b) :
    slot (panel p) z i≤slot (panel p) v j := by
  by_cases k : slot (panel p) v j<slot (panel p) z i
  · have m := separated (q:=panel p) k
    have h := (window r a).1
    have g := (window s b).2
    omega
  omega

theorem prior (l : live p z i) (k : live p v j)
    (d : beginAt p z<day p v j a) (e : day p v j a<day p z i true) :
    z=v ∧ (j<i ∨ (j=i ∧ a=false)) := by
  have g : base (panel p) z≤slot (panel p) v j := by
    by_cases f : slot (panel p) v j<base (panel p) z
    · have b : limit (panel p) (slot (panel p) v j)≤beginAt p z := separated f
      have r := (window k a).2
      omega
    omega
  obtain ⟨rfl,m⟩ := inside l.1 k.1 g (near k l e)
  refine ⟨rfl,?_⟩
  by_cases h : j=i
  · subst j
    cases a
    · exact .inr ⟨rfl,rfl⟩
    omega
  exact .inl (by omega)

theorem noMarker (l : live p z i)
    (d : beginAt p z<beginAt p v) (e : beginAt p v<day p z i true) : False := by
  have g : base (panel p) z≤base (panel p) v := by
    by_cases h : base (panel p) v<base (panel p) z
    · exact False.elim (Nat.not_lt_of_ge (ordered (Nat.le_of_lt h)) d)
    omega
  have b : base (panel p) v≤slot (panel p) z i := by
    by_cases h : slot (panel p) z i<base (panel p) v
    · have q : limit (panel p) (slot (panel p) z i)≤beginAt p v := separated h
      have r := (window l true).2
      omega
    omega
  have f := (inside l.1 (Serial.room (panel p) v).1 g b).1
  subst v
  omega

/-- Samples such as those after an additional, strictly increasing
  time change can use the same event order proof. -/
structure Frame (p : CTS.Program) (obs : Nat → Bool)
    (photo : Word → Nat → Bool → Bool) : Prop where
  marker : ∀z,obs (beginAt p z)=true
  sample : ∀ {z i},live p z i → ∀a,obs (day p z i a)=photo z i a
  high : ∀t,obs t=true → (∃z,t=beginAt p z) ∨
    (∃z i a,live p z i ∧ t=day p z i a ∧ photo z i a=true)

variable {obs : Nat → Bool} {photo : Word → Nat → Bool → Bool}

theorem Frame.process (view : Frame p obs photo) (g : live p z i ∧ good (photo z) i) :
    alarm obs (day p z i true) := by
  obtain ⟨l,u,v,b⟩ := g
  refine ⟨signs _ _ _ true,(view.sample l true).trans u,beginAt p z,afterStart l _,zero p z,
    view.marker z,?_⟩
  intro t d e
  by_cases h : obs t=true
  · rcases view.high t h with ⟨y,rfl⟩|⟨y,j,a,r,rfl,s⟩
    · exact False.elim (noMarker l d e)
    obtain ⟨rfl,f⟩ := prior l r d e
    rcases f with f|⟨rfl,rfl⟩
    · rw [b j f a] at s;contradiction
    rw [v] at s
    contradiction
  simpa using h

theorem Frame.recover (view : Frame p obs photo) (h : alarm obs t) :
    ∃z i,(live p z i ∧ good (photo z) i) ∧ t=day p z i true := by
  obtain ⟨m,g,s,d,b,y,c⟩ := h
  rcases view.high t g with ⟨z,rfl⟩|⟨z,i,a,l,rfl,x⟩
  · have := zero p z;omega
  rcases view.high s y with ⟨v,rfl⟩|⟨v,j,r,_,rfl,_⟩
  · have u : day p z i a%3=if a then 2 else 1 := signs _ _ _ _
    obtain rfl : a=true := by cases a <;> simp_all
    have e : beginAt p v=beginAt p z := by
      by_cases k : beginAt p v<beginAt p z
      · have q := c _ k (afterStart l _)
        rw [view.marker] at q
        contradiction
      by_cases r : beginAt p z<beginAt p v
      · exact False.elim (noMarker l r d)
      omega
    rw [e] at c
    refine ⟨z,i,⟨l,x,?_,?_⟩,rfl⟩
    · exact (view.sample l false).symm.trans (c _ (afterStart l _) (boundsAt l).2.1)
    intro j k a
    have f : live p z j := ⟨Nat.lt_trans k l.1,l.2⟩
    exact (view.sample f a).symm.trans (c _ (afterStart f _) (old l a k))
  have u : day p v j r%3=if r then 2 else 1 := signs _ _ _ _
  split at u <;> omega

theorem original (p : CTS.Program) (w : Word) :
    Frame p (signal p ((Queue.code p).row w)) (value p ((Queue.code p).row w)) :=
  ⟨marker p w,fun l => sample w l,fun t => (high p w t).mp⟩

theorem process (g : wins p ((Queue.code p).row w) z i) :
    alarm (signal p ((Queue.code p).row w)) (day p z i true) :=
  (original p w).process g

theorem recover (h : alarm (signal p ((Queue.code p).row w)) t) :
    ∃z i,wins p ((Queue.code p).row w) z i ∧ t=day p z i true :=
  (original p w).recover h

end Rule30.TrackPairRead.Short
