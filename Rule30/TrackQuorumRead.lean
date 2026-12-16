import Rule30.TrackQuorumTaps

/-! A quiet tape is determined by a bounded prefix if at least
one of every two possible histories at each first disagreement
is obliged to report. The condition need only hold at the two
taps per Weave letter identified in TrackQuorumTaps. -/
namespace Rule30.TrackQuorum
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

abbrev Alarm := Row → Nat → Prop
def Heard (A : Alarm) (cut : Nat) (x : Row) := ∃t,cut≤t ∧ A x t
def Covers (p : CTS.Program) (A : Alarm) (cut h : Nat) :=
  ∀n,h≤n → ∀d,1≤d → d≤2 → ∀x y,
    Rightmost x y (ray p n d) → Heard A cut x ∨ Heard A cut y

variable {p : CTS.Program} {A : Alarm} {cut h : Nat}

theorem Covers.unique (ok : Covers p A cut h) (z : Word) (l : h≤z.length)
    {a b : Word} (u : ¬Heard A cut (seed p (z++a))) (v : ¬Heard A cut (seed p (z++b))) :
    a=b := by
  apply Classical.byContradiction
  intro e
  obtain ⟨n,d,b₁,b₂,b₃,f⟩ := distinct p z e
  exact (ok n (by omega) d b₂ b₃ _ _ f).elim u v

private theorem count (h : Nat) (Q : Word → Prop)
    (r : ∀z : Word,h≤z.length → ∀u v : Word,Q (z++u) → Q (z++v) → u=v) :
    ∃pool : List Word,pool.length≤2^h ∧ ∀w : Word,h≤w.length → Q w → w∈pool := by
  induction h generalizing Q with
  | zero =>
    by_cases e : ∃u,Q u
    · obtain ⟨u,b⟩ := e
      refine ⟨[u],by simp,fun w _ a => ?_⟩
      exact List.mem_singleton.mpr (r [] (by decide) w u a b)
    exact ⟨[],by decide,fun w _ a => False.elim (e ⟨w,a⟩)⟩
  | succ h ih =>
    have part (b : Bool) := ih (fun w => Q (b::w)) (fun z l =>
      r (b::z) (by rw [List.length_cons];omega))
    obtain ⟨s,f,g⟩ := part false
    obtain ⟨t,a,b⟩ := part true
    refine ⟨s.map (false::·) ++ t.map (true::·),?_,?_⟩
    · rw [List.length_append,List.length_map,List.length_map,Nat.pow_succ];omega
    rintro (_ | ⟨u,w⟩) hw q
    · rw [List.length_nil] at hw;omega
    rw [List.length_cons] at hw
    rw [List.mem_append]
    cases u
    · exact Or.inl (List.mem_map.mpr ⟨w,g _ (by omega) q,rfl⟩)
    exact Or.inr (List.mem_map.mpr ⟨w,b _ (by omega) q,rfl⟩)

/-- At most 2^h quiet words of length at least h, counting
all lengths together, and no length bound on the computation. -/
theorem Covers.capacity (ok : Covers p A cut h) :
    ∃pool : List Word,pool.length≤2^h ∧
      ∀w : Word,h≤w.length → ¬Heard A cut (seed p w) → w∈pool :=
  count h (fun w => ¬Heard A cut (seed p w)) (fun z l _ _ => ok.unique z l)

theorem Covers.long (ok : Covers p A cut h) :
    ∃N : Nat,∀w : Word,N≤w.length → Heard A cut (seed p w) := by
  obtain ⟨pool,_,inc⟩ := ok.capacity
  have limit (v : List Word) (w : Word) (b : w∈v) :
      w.length≤(v.map List.length).sum := by
    induction v with
    | nil => contradiction
    | cons u v ih =>
      rw [List.mem_cons] at b
      rw [List.map_cons,List.sum_cons]
      rcases b with rfl | g
      · omega
      have := ih g
      omega
  refine ⟨h+(pool.map List.length).sum+1,fun w l => ?_⟩
  apply Classical.byContradiction
  intro e
  have := limit pool w (inc w (by omega) e)
  omega

/-- The region strictly east of ray j at all times, including
observations earlier and later than the sampled point. -/
abbrev View := Nat → Nat → Bool
def view (x : Row) (j : Int) : View := fun t i => run x t (j+1+t+i)
abbrev Guess := Nat → View → Bool
def mismatch (site : Nat → Int) (g : Guess) : Alarm := fun x t =>
  run x t (site t)≠g t (view x (site t-t))

theorem same {x y : Row} {j : Int} (a : Rightmost x y j) : view x j=view y j := by
  funext t i
  have f := (Ruler.front a t).2 (j+1+i) (by omega)
  rw [Ruler.frame,Ruler.frame,show j+1+↑i+↑t=j+1+↑t+↑i by omega] at f
  exact f

theorem disagree {x y : Row} {j : Int} (a : Rightmost x y j)
    {site : Nat → Int} {t : Nat} (e : site t=j+t) (g : Guess) :
    mismatch site g x t ∨ mismatch site g y t := by
  rw [mismatch,mismatch,e,show j+↑t-↑t=j by omega,same a]
  exact (show ∀b c d : Bool,b≠c → b≠d ∨ c≠d by decide) _ _ _ (Ruler.front a t).1

def Visits (p : CTS.Program) (site : Nat → Int) (cut h : Nat) :=
  ∀n,h≤n → ∀d,1≤d → d≤2 → ∃t : Nat,cut≤t ∧ site t=ray p n d+t

theorem Visits.covers {site : Nat → Int} (vst : Visits p site cut h) (g : Guess) :
    Covers p (mismatch site g) cut h := by
  intro n l d b c x y a
  obtain ⟨t,u,v⟩ := vst n l d b c
  rcases disagree a v g with e | e
  · exact Or.inl ⟨t,u,e⟩
  exact Or.inr ⟨t,u,e⟩

theorem visits (p : CTS.Program) {site : Nat → Int} (a : TrackLyric.Rays.crosses site)
    (cut : Nat) : ∃h,Visits p site cut h := by
  obtain ⟨k,e⟩ := a cut
  refine ⟨(-k).toNat,fun n l d b _ => e (ray p n d) ?_⟩
  have := bound p (24*n+d)
  unfold ray
  omega

theorem station (p : CTS.Program) (s : Int) (cut h : Nat)
    (l : (cut:Int)≤s+4+24*(h:Int)) : Visits p (fun _ => s) cut h := by
  intro n b d c _
  refine ⟨(s-ray p n d).toNat,?_⟩
  dsimp only [ray]
  have := bound p (24*n+d)
  exact ⟨by omega,by omega⟩

end Rule30.TrackQuorum
