import Rule30.TrackLyricWestRapidPair

/-! The only variable state is the strobe q, a survey/live bit and
the B bit. Each enabled B records the raw bit. The following A
selects a command, continues the column scan, or reports an empty
physical queue. The column and subphase are never stored. -/
namespace Rule30.TrackLyric.West.Rapid
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1200

structure Mark where
  q : Nat
  live : Bool
  b : Bool
  deriving DecidableEq

def blank : Mark := ⟨0,false,false⟩

def hit (p : CTS.Program) (q t d : Nat) :=
  place p t<Slots.span p q ∧ date p q (place p t) d=t

instance (p : CTS.Program) (q t d : Nat) : Decidable (hit p q t d) := by
  unfold hit
  infer_instance

def answer (p : CTS.Program) (c : Mark) (a : Bool) : Mark :=
  if c.b then ⟨Slots.increment p c.q c.live a,c.live,false⟩
  else if a then
    if c.live then blank else ⟨Slots.reopen p c.q,true,false⟩
  else c

def update (p : CTS.Program) (c : Mark) (t : Nat) (a : Bool) : Mark :=
  if hit p c.q t (shift c.live+1) then answer p c a
  else if hit p c.q t (shift c.live) then {c with b:=a} else c

def alarm (p : CTS.Program) (c : Mark) (t : Nat) (a : Bool) :=
  hit p c.q t (shift c.live+1) ∧ c.live=true ∧ c.b=false ∧ a=true

def register (p : CTS.Program) (f : Nat → Bool) : Nat → Mark
  | 0 => blank
  | t+1 => update p (register p f t) t (f t)

def rings (p : CTS.Program) (f : Nat → Bool) (t : Nat) :=
  alarm p (register p f t) t (f t)

def ready (p : CTS.Program) (f : Nat → Bool) (c : Mark) (t : Nat) :=
  register p f t=c ∧ ∀u,u<t → ¬rings p f u

def idle (p : CTS.Program) (c : Mark) (s t : Nat) :=
  ∀u,s≤u → u<t → ¬hit p c.q u (shift c.live) ∧ ¬hit p c.q u (shift c.live+1)

variable {p : CTS.Program} {f : Nat → Bool} {t s q i j d r : Nat} {c : Mark}

theorem selected (l : i<Slots.span p q) (s : d<8) :
    hit p q (date p q i d) d := by
  rw [hit,(decode l s).2.1]
  exact ⟨l,rfl⟩

theorem current (h : hit p q t d) (a : d<8) :
    label p t=q ∧ serial p t%8=d := by
  have b := decode h.1 a
  rw [h.2] at b
  exact ⟨b.1,b.2.2⟩

theorem previous (u : ready p f c t) (l : hit p c.q t (shift c.live)) :
    ready p f {c with b:=f t} (t+1) := by
  have e : ¬hit p c.q t (shift c.live+1) := by
    intro h
    have := (current l (Nat.lt_of_succ_lt (plenty c.live))).2
    have := (current h (plenty c.live)).2
    omega
  refine ⟨by rw [register,u.1,update,if_neg e,if_pos l],?_⟩
  intro y g
  by_cases b : y=t
  · subst y;rw [rings,u.1];exact fun h => e h.1
  exact u.2 y (by omega)

theorem answered (u : ready p f c t) (l : hit p c.q t (shift c.live+1))
    (d : ¬(c.live=true ∧ c.b=false ∧ f t=true)) : ready p f (answer p c (f t)) (t+1) := by
  refine ⟨by rw [register,u.1,update,if_pos l],?_⟩
  intro y g
  by_cases b : y=t
  · subst y;rw [rings,u.1];exact fun h => d h.2
  exact u.2 y (by omega)

theorem wait (u : ready p f c s) (a : s≤t) (l : idle p c s t) : ready p f c t := by
  induction a with
  | refl => exact u
  | @step t b ih =>
    have r := ih (fun i d h => l i d (by omega))
    have z := l t b (Nat.lt_succ_self _)
    refine ⟨by rw [register,r.1,update,if_neg z.2,if_neg z.1],?_⟩
    intro y g
    by_cases h : y=t
    · subst y;rw [rings,r.1];exact fun e => z.2 e.1
    exact r.2 y (by omega)

theorem tooEarly (a : t<date p c.q 0 (shift c.live)) :
    ¬hit p c.q t (shift c.live) ∧ ¬hit p c.q t (shift c.live+1) := by
  have y {d : Nat} (b : shift c.live≤d) : ¬hit p c.q t d := by
    rintro ⟨_,v⟩
    have e : date p c.q 0 (shift c.live)≤date p c.q (place p t) d := by
      by_cases h : place p t=0
      · rw [h]
        rcases Nat.eq_or_lt_of_le b with rfl|z
        · exact Nat.le_refl _
        exact Nat.le_of_lt (stage z)
      exact Nat.le_of_lt (column (Nat.lt_of_succ_lt (plenty _)) (Nat.pos_of_ne_zero h))
    omega
  exact ⟨y (Nat.le_refl _),y (Nat.le_succ _)⟩

theorem nextSlot (u : ready p f c s) (a : s≤date p c.q 0 (shift c.live)) :
    ready p f c (date p c.q 0 (shift c.live)) := wait u a (fun _ _ h => tooEarly h)

end Rule30.TrackLyric.West.Rapid
