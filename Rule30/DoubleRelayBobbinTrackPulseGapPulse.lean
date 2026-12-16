import Rule30.DoubleRelayBobbinTrackPulseGapReply

/-! Recover one start and one completion per question from the sole
column at site two. The latter is delayed by eight ticks exactly when
the second pulse is visible. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Plan
set_option Elab.async false

def first (X : Nat → Row) (t : Nat) :=
  mark X t ∧ ∀s,t=s+8 → ¬mark X s
def last (X : Nat → Row) (t : Nat) :=
  mark X t ∧ ¬mark X (t+8)

def arrive (p : Plan) (X : Nat → Row) (t : Nat) :=
  if p.pair && X (t+8) 2 then t+8 else t

theorem bounds (p : Plan) (X : Nat → Row) (t : Nat) :
    t≤p.arrive X t ∧ p.arrive X t≤t+8 := by
  unfold arrive
  split <;> omega

variable {p : Plan} {X : Nat → Row} {x : Row} {t : Nat}

theorem Follows.opening (f : p.Follows X) (g : p.Installed (X 0)) (t : Nat) :
    first X t ↔ p.ask t=true := by
  rw [first,f.announcement g]
  constructor
  · rintro ⟨a|⟨s,_,a,rfl,_⟩,w⟩
    · exact a
    exact False.elim (w s rfl ((f.announcement g s).mpr (Or.inl a)))
  intro a
  refine ⟨Or.inl a,?_⟩
  intro s d m
  rcases (f.announcement g s).mp m with e|⟨j,_,e,q,_⟩
  · have := isolated a e
    omega
  have := isolated a e
  omega

theorem Follows.noThird (f : p.Follows X) (g : p.Installed (X 0)) (a : p.ask t=true) :
    ¬mark X (t+8+8) := by
  intro m
  rcases (f.announcement g _).mp m with e|⟨j,_,e,q,_⟩
  · have := isolated a e
    omega
  have := isolated a e
  omega

theorem Follows.closing (f : p.Follows X) (g : p.Installed (X 0)) (t : Nat) :
    last X t ↔ ∃s,p.ask s=true ∧ t=p.arrive X s := by
  constructor
  · rintro ⟨m,r⟩
    rcases (f.announcement g t).mp m with a|⟨j,b,a,rfl,w⟩
    · have e := mt (f.again g a).mpr r
      exact ⟨t,a,by rw [arrive,if_neg]; simpa using e⟩
    exact ⟨j,a,by simp [arrive,b,w]⟩
  rintro ⟨s,a,rfl⟩
  rw [arrive]
  split
  · rename_i w
    exact ⟨(f.again g a).mpr (by simpa only [Bool.and_eq_true] using w),f.noThird g a⟩
  · rename_i w
    exact ⟨(f.announcement g s).mpr (Or.inl a),
      fun u => w (by simpa only [Bool.and_eq_true] using (f.again g a).mp u)⟩

theorem done (g : p.Installed x) (a : p.ask t=true) :
    p.arrive (run x) t =
      if p.pair && !block (run x t) then t+8 else t := by
  rw [arrive,answer g a]

theorem intact (g : p.Installed x) (a : p.ask t=true) (c : Bool) (u : Nat) :
    first (changed x t c) u ↔ p.ask u=true := by
  obtain ⟨h,w,_⟩ := alternate g a c
  exact h.opening w u

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Plan
