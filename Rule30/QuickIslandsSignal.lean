import Rule30.QuickIslandsEdit
import Rule30.Plan.Packed

/-! The two physical columns at sites 1 and 2, in chronological
order with the earliest sample in bit zero. The four primitive
instructions supply exact words from their existing local boxes. -/
namespace Rule30.Quick.Islands.Signal
open Decade (Rail Schedule packed)
open Seven.Mixer (Good emitTrace)
open Rule30.Plan.Packed (join join_left join_right bit)

abbrev TapePair := Nat × Nat

def stack (n : Nat) (p q : TapePair) : TapePair :=
  (join 1 n p.1 q.1,join 1 n p.2 q.2)

def sees (u : Row) (n : Nat) (p : TapePair) :=
  ∀ t<n, run u t 1=p.1.testBit t ∧ run u t 2=p.2.testBit t

variable {u : Row} {p q : TapePair} {m n : Nat} {v : Bool} {r : Rail}

theorem earlier {t : Nat} (l : t<m) (a b : Nat) :
    (join 1 m a b).testBit t=a.testBit t := by
  simpa [bit] using join_left (L:=1) (x:=a) (y:=b) (j:=0) (by decide) l

theorem later {t : Nat} (l : m≤t) (a b : Nat) :
    (join 1 m a b).testBit t=b.testBit (t-m) := by
  simpa [bit] using join_right (L:=1) (x:=a) (y:=b) (j:=0) l

theorem sees.add (a : sees u m p) (b : sees (run u m) n q) :
    sees u (m+n) (stack m p q) := by
  intro t l
  simp only [stack]
  by_cases e : t<m
  · rw [earlier e,earlier e]
    exact a _ e

  have g : m≤t := by omega
  rw [later g,later g]
  have c := b (t-m) (by omega)
  rwa [←run_add,Nat.add_sub_of_le g] at c

theorem physical {x : Nat} {f : Schedule} (r : Rail) (a : Decade.Accepts x f n)
    (b : ∀ t<n,(Decade.word x f t).testBit 0=p.1.testBit t ∧
      (Decade.word x f t).testBit 1=p.2.testBit t) :
    sees (Decade.start r f n x) n p := by
  intro t l
  rw [a.run _ _ (by omega)]
  exact b _ l

theorem rest_step (h : State (before passive r) v u) : sees u 15 restTrace := by
  obtain ⟨x,g,rfl⟩ := h
  exact physical r (rest_quiet g).legal (fun _ => rest_columns g)

theorem switch_step (h : State (before latch r) v u) : sees u 45 switchTrace := by
  obtain ⟨x,g,rfl⟩ := h
  exact physical r (switch_quiet g).legal (fun _ => switch_columns g)

theorem bridge_step (h : State (before trim r) v u) : sees u 66 bridgeTrace := by
  obtain ⟨x,g,rfl⟩ := h
  exact physical r (bridge_quiet g).legal (fun _ => bridge_columns g)

theorem read_step (h : State (before read r) v u) : sees u 54 (emitTrace v) := by
  obtain ⟨x,g,rfl⟩ := h
  exact physical r (Seven.Mixer.emit g).legal (fun _ => Seven.Mixer.emit_columns g)

theorem read_next (h : State (before read r) v u) :
    State r (!v) (run u 54) := by
  obtain ⟨x,g,rfl⟩ := h
  have q := Seven.Mixer.emit g
  exact ⟨_,q.next,q.legal.final r⟩

def double := stack 15 restTrace restTrace
def wait60 := stack 30 double double
def lead (a : Bool) := if a then stack 45 switchTrace restTrace else wait60
def center (b v : Bool) :=
  if b then stack 54 (emitTrace v) bridgeTrace else stack 60 wait60 wait60
def slot (a b v : Bool) :=
  stack 60 (lead a) (stack 120 (center b (v ^^ a)) wait60)

theorem double_step (h : State (before pair r) v u) : sees u 30 double := by
  rw [pair,together] at h
  exact (rest_step h).add (rest_step (pause h).2)

theorem wait_step (h : State (before idle r) v u) : sees u 60 wait60 := by
  rw [idle,together] at h
  exact (double_step h).add (double_step (both h).2)

theorem lead_step (a : Bool) (h : State (before (start a) r) v u) : sees u 60 (lead a) := by
  cases a
  · exact wait_step h
  change State (before (chain latch passive) r) v u at h
  rw [together] at h
  have y := (travel (n:=45) (f:=switch) (v:=v) (w:=v) switch_quiet h).2
  exact (switch_step h).add (rest_step y)

theorem center_step (b : Bool) (h : State (before (test b) r) v u) :
    sees u 120 (center b v) := by
  cases b
  · change State (before (chain idle idle) r) v u at h
    rw [together] at h
    exact (wait_step h).add (wait_step (still h).2)
  change State (before (chain read trim) r) v u at h
  rw [together] at h
  exact (read_step h).add (bridge_step (read_next h))

theorem last180 (b : Bool) (h : State (before (chain (test b) idle) r) v u) :
    sees u 180 (stack 120 (center b v) wait60) := by
  rw [together] at h
  exact (center_step b h).add (wait_step (probe b h).2)

theorem full {P : Plan} {k : Nat} (h : State (rail P k) v u) :
    sees u 240 (slot (P k).first (P k).second v) := by
  rw [unroll,Op.west,phase,together] at h
  exact (lead_step _ h).add (last180 _ (write _ h).2)

end Rule30.Quick.Islands.Signal
