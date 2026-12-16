import Rule30.TrackChimeDividerContact

/-! A ray is transparent or a writer according to the first pulse
alone. Its decision, symbol and table phase all latch at that pulse.
Later pulses cannot alter the chosen gate. -/
namespace Rule30.TrackChime.Divider
open HiddenTile.Ivy.Fifo (Word cursor line)
set_option Elab.async false
set_option maxHeartbeats 300000

variable {α : Type}

def latch (f : Wire) (g : Nat → α) : Nat → Option α
  | 0 => none
  | n+1 =>
    match latch f g n with
    | some x => some x
    | none => if f n then some (g n) else none

theorem unlatched {f : Wire} {n q : Nat} (h : Train f n q) (g : Nat → α)
    (k : Nat) (v : k≤n) : latch f g k=none := by
  induction k with
  | zero => rfl
  | succ k ih => simp [latch,ih (by omega),h.earlier (show k<n by omega)]

theorem latched {f : Wire} {n q : Nat} (h : Train f n q) (g : Nat → α)
    (k : Nat) (v : n≤k) : latch f g (k+1)=some (g n) := by
  induction k with
  | zero =>
    rw [show n=0 by omega] at h ⊢
    simp [latch,h.start]
  | succ k ih =>
    by_cases b : k+1=n
    · rw [b,latch,unlatched h _ _ (by omega),h.start];rfl
    rw [latch,ih (by omega)]

structure Bus (p : CTS.Program) where
  wire : Wire
  mode : Nat → Fin p.size

structure Action (p : CTS.Program) where
  k : Fin p.size
  install : Bool
  command : Option Bool

variable (p : CTS.Program) (w : Word)

def sense (u : Nat) (z : Bus p) (t : Nat) : Action p :=
  ⟨z.mode t,(Sieve.lamp p w t u).expired,Sieve.output p w t u⟩

def emit (u : Nat) (z : Bus p) (t : Nat) : Bool × Fin p.size :=
  match latch z.wire (sense p w u z) (t+1) with
  | none => (false,z.mode t)
  | some a =>
    if a.install then
      (gate p w u (p.rules a.k) a.command z.wire t,Drum.rotate p a.k)
    else (z.wire t,a.k)

def shift (u : Nat) (z : Bus p) : Bus p :=
  ⟨fun t => (emit p w u z t).1,fun t => (emit p w u z t).2⟩

def ring (u : Nat) (z : Bus p) (t : Nat) :=
  z.wire t && (latch z.wire (sense p w u z) t).isNone &&
    (Sieve.lamp p w t u).expired && (Sieve.output p w t u).isNone

def Matches (i : Nat) (z : Bus p) :=
  Good p w i z.wire ∧ ∀t,z.wire t=true → z.mode t=cursor p i

variable {p : CTS.Program} {w : Word} {i : Nat} {z : Bus p}

theorem leading (g : Matches p w i z) (u t : Nat) (l : t<stamp p w i) :
    emit p w u z t=(false,z.mode t) := by
  rw [emit,unlatched g.1 _ _ l]

theorem arrival (g : Matches p w i z) (u t : Nat) (l : stamp p w i≤t) :
    emit p w u z t=
      if (Sieve.lamp p w (stamp p w i) u).expired then
        (gate p w u (p.rules (cursor p i)) (Sieve.output p w (stamp p w i) u) z.wire t,
          cursor p (i+1)) else (z.wire t,cursor p i) := by
  have h : Train z.wire (stamp p w i) (span p w i) := g.1
  rw [emit,latched h _ _ l]
  simp only [sense,g.2 _ h.start,Drum.turns]

theorem endpoint (p : CTS.Program) (w : Word) (i : Nat) :
    (Sieve.lamp p w (stamp p w i) (Sieve.duration p w i)).expired=true := by
  obtain ⟨_,a,b⟩ := Sieve.exponent p w Drum.once i
  exact (Sieve.expired (Sieve.unit p w) a b).mpr rfl

theorem command (p : CTS.Program) (w : Word) (i : Nat) :
    Sieve.output p w (stamp p w i) (Sieve.duration p w i)=(line p w i).head? :=
  ((Sieve.report p w Drum.once i _).mp (endpoint p w i)).2

theorem first (g : Matches p w i z) (u t : Nat) :
    ring p w u z t=true ↔ t=stamp p w i ∧ u=Sieve.duration p w i ∧ line p w i=[] := by
  have h : Train z.wire (stamp p w i) (span p w i) := g.1
  by_cases f : t<stamp p w i
  · simp [ring,h.earlier f,Nat.ne_of_lt f]
  by_cases r : stamp p w i<t
  · obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
    subst t
    rw [ring,latched h _ k (by omega)]
    simp [Nat.ne_of_gt r]
  rw [show t=stamp p w i by omega,ring,unlatched h _ _ (Nat.le_refl _),h.start]
  simp only [Option.isNone_none,Bool.true_and,Bool.and_eq_true,eq_self,true_and]
  have d := Sieve.report p w Drum.once i u
  change (Sieve.lamp p w (stamp p w i) u).expired=true ↔ _ at d
  rw [d]
  unfold stamp
  cases e : line p w i <;> simp [e]
  · rintro rfl
    exact (command p w i).trans (by rw [e];rfl)
  · intro _ y
    rw [y]
    simp

end Rule30.TrackChime.Divider
