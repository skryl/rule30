import Rule30.PentaTollEastStrikeGridFifoEchoAlarm

/-! A prompt signal in bounded spatial support. The center zigzags
between −8 and −7 and pauses twice in each period. The detector sees
011 followed by 10 at the last two sites. It never inspects the time or
position. A match during motion or on the earlier pause is impossible. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo.Prompt
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 700

def center (t : Nat) : Int :=
  if t%2=1 ∨ t%3670016=3215284 then -8 else -7

def front (x : Row) (i : Int) := x (i-1)=false ∧ x i=true ∧ x (i+1)=true

def heard (x : Row) (t : Nat) :=
  front (run x t) (center t) ∧ Step.rear (run x (t+1)) (center (t+1))

variable {x : Row} {i : Int} {t : Nat}

theorem period (t : Nat) : center (t+3670016)=center t := by
  rw [center,center]
  split <;> split <;> omega

theorem range (t : Nat) : center t= -8 ∨ center t= -7 := by rw [center];split <;> simp

theorem speed (t : Nat) : center t-1≤center (t+1) ∧ center (t+1)≤center t+1 := by
  have := range t
  have := range (t+1)
  omega

theorem stops (t : Nat) : center (t+1)=center t ↔
    center t= -8 ∧ (t%3670016=3215284 ∨ (t+1)%3670016=3215284) := by
  rw [center,center]
  split <;> split <;> omega

theorem next (h : front x i) : Step.rear (Rule30.step x) i := by
  obtain ⟨a,b,c⟩ := h
  simp only [Step.rear,Rule30.step,localRule,show i+1-1=i by omega,a,b,c,Bool.true_or]
  decide

theorem validate (x : Row) (t : Nat) :
    heard x t ↔ center (t+1)=center t ∧ front (run x t) (center t) := by
  rw [heard,run]
  constructor
  · rintro ⟨h,a,b⟩
    have d := next h
    have := speed t
    refine ⟨?_,h⟩
    by_cases l : center (t+1)=center t-1
    · rw [l,show center t-1+1=center t by omega,d.1] at b
      contradiction
    by_cases v : center (t+1)=center t+1
    · rw [v,d.2] at a
      contradiction
    omega
  rintro ⟨g,h⟩
  rw [g]
  exact ⟨h,next h⟩

variable {α : Type} {z : Spool.Job α} {n p : Nat} {P : Prop}

theorem frame (e : Ended z n P) (h : Warm.Matches z x) (u : original x p) :
    Step.front (run x p) (-8) := by
  have q := ((e.one h p).mp u).2
  let k := 7*(n/7)+6
  have l : k<z.size := by rw [e.size];unfold k Spool.limit;omega
  have s : p=524288*k+69537+19 := by rw [q];unfold tick k;omega
  have r := u.2
  rw [s,run_add] at r ⊢
  apply Step.ready _ r
  have w := Warm.turn e.valid h l
  rw [run_add]
  apply w.2
  have f := w.1.contact
  rw [←run_add] at f
  rw [←run_add,show 524288*k+69537+19=524288*k+69556 by omega,f] at r
  exact r

theorem exact (e : Ended z n P) (h : Warm.Matches z x) (t : Nat) :
    heard x t ↔ original x t := by
  rw [validate]
  constructor
  · rintro ⟨r,a⟩
    obtain ⟨w,l⟩ := (stops t).mp r
    rw [w] at a
    rcases l with g|g
    · exact ⟨g,a.2.1⟩
    have d : Step.rear (run x (t+1)) (-8) := next a
    have b := frame e h (p:=t+1) ⟨g,d.1⟩
    exact False.elim (Bool.false_ne_true (d.2.symm.trans b.2.2.1))
  intro u
  have a : center t= -8 := by rw [center,if_pos (.inr u.1)]
  have b := frame e h u
  exact ⟨(stops t).mpr ⟨a,.inl u.1⟩,by rw [a];exact ⟨b.1,b.2.1,b.2.2.1⟩⟩

theorem signal (e : Ended z n P) (h : Warm.Matches z x) (t : Nat) :
    heard x t ↔ P ∧ t=tick n := by rw [exact e h,e.one h]

theorem order {w : List Bool} (h : ∀i,i<8 → x i=Order.encoding.row w i) (t : Nat) :
    heard x t ↔ Stops Order.program w ∧ t=tick (Order.compile w).length := by
  rw [Order.built] at h
  exact signal (orderEnd w) h t

theorem growth (a : Growth.Table) {w : List Bool} (h : ∀i,i<8 → x i=Uniform.encoding.row w i)
    (t : Nat) : heard x t ↔ Stops (Growth.program a) w ∧ t=tick w.length := by
  rw [Uniform.built] at h
  exact signal (programEnd _ _ (Growth.correct a w)) h t

theorem uniform {w : List Bool} (h : ∀i,i<8 → x i=Uniform.encoding.row w i) (t : Nat) :
    heard x t ↔ Stops Tag.program w ∧ t=tick w.length := by
  rw [Uniform.built] at h
  exact signal (programEnd _ _ (Uniform.correct w)) h t

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo.Prompt
