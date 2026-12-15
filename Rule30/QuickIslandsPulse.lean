import Rule30.QuickIslandsRest
import Rule30.QuickIslandsSwitch
import Rule30.QuickIslandsBridge

/-! An optional 60-tick switch, then an optional probe and an idle
interval. Both opcodes have the same length and the same first
difference at site zero. Each probe restores the incoming bit. -/
namespace Rule30.Quick.Islands
open Decade (Rail Schedule rewind packed)

structure Pulse where
  length : Nat
  drive : Schedule

def before (p : Pulse) (r : Rail) := rewind r p.drive 0 p.length

def chain (p q : Pulse) : Pulse :=
  ⟨p.length+q.length,fun t => if t<p.length then p.drive t else q.drive (t-p.length)⟩

private theorem two (r : Rail) (f : Schedule) (i m n : Nat) :
    rewind r f i (m+n)=rewind (rewind r f (i+m) n) f i m := by
  induction m generalizing i with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih =>
    rw [Nat.succ_add,rewind,rewind,ih,show i+1+m=i+(m+1) by omega]

theorem together (p q : Pulse) (r : Rail) :
    before (chain p q) r=before p (before q r) := by
  let s := (chain p q).drive
  have a (n i : Nat) :
      rewind r s (p.length+i) n=rewind r q.drive i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      have e : s (p.length+i)=q.drive i := by
        simp only [s,chain,if_neg (show ¬p.length+i<p.length by omega)]
        rw [show p.length+i-p.length=i by omega]
      rw [rewind,rewind,e,Nat.add_assoc,ih]
  have b (n i : Nat) (h : i+n≤p.length) (v : Rail) :
      rewind v s i n=rewind v p.drive i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      have e : s i=p.drive i := if_pos (by omega)
      rw [rewind,rewind,e,ih _ (by omega)]
  change rewind r s 0 (p.length+q.length)=_
  have u := a q.length 0
  rw [Nat.add_zero] at u
  rw [two, Nat.zero_add, b _ _ (by omega), u]
  rfl

def passive : Pulse := ⟨15,rest⟩
def latch : Pulse := ⟨45,switch⟩
def trim : Pulse := ⟨66,bridge⟩
def read : Pulse := ⟨54,Seven.Mixer.Op.emit.schedule⟩
def pair := chain passive passive
def idle := chain pair pair
def changeBit := chain latch passive
def start (d : Bool) := if d then changeBit else idle
def test (d : Bool) := if d then chain read trim else chain idle idle

def phase (a b : Bool) := chain (start a) (chain (test b) idle)

theorem span (a b : Bool) : (phase a b).length=240 := by
  cases a <;> cases b <;> rfl

variable {v : Bool} {r : Rail} {u : Row}

theorem pause (h : State (before passive r) v u) :
    Silent u 15 ∧ State r (!v) (run u 15) :=
  travel (f:=rest) rest_quiet h

theorem both (h : State (before pair r) v u) :
    Silent u 30 ∧ State r v (run u 30) := by
  rw [pair,together] at h
  obtain ⟨a,x⟩ := pause h
  obtain ⟨b,y⟩ := pause x
  rw [Bool.not_not,←run_add] at y
  exact ⟨a.add b,y⟩

theorem still (h : State (before idle r) v u) :
    Silent u 60 ∧ State r v (run u 60) := by
  rw [idle,together] at h
  obtain ⟨a,x⟩ := both h
  obtain ⟨b,y⟩ := both x
  rw [←run_add] at y
  exact ⟨a.add b,y⟩

theorem write (d : Bool) (h : State (before (start d) r) v u) :
    Silent u 60 ∧ State r (v ^^ d) (run u 60) := by
  cases d
  · rw [Bool.xor_false];exact still h
  change State (before (chain latch passive) r) v u at h
  rw [together] at h
  obtain ⟨a,x⟩ := travel (n:=45) (f:=switch) (v:=v) (w:=v) switch_quiet h
  obtain ⟨b,y⟩ := pause x
  rw [←run_add] at y
  rw [Bool.xor_true]
  exact ⟨a.add b,y⟩

theorem probe (d : Bool) (h : State (before (test d) r) v u) :
    (∀ t<120, watch.fires (run u t) ↔ d=true ∧ v=false ∧ t=17) ∧
    State r (v ^^ d) (run u 120) := by
  cases d
  · change State (before (chain idle idle) r) v u at h
    rw [together] at h
    obtain ⟨a,x⟩ := still h
    obtain ⟨b,y⟩ := still x
    rw [←run_add] at y
    rw [Bool.xor_false]
    exact ⟨fun t lt => iff_of_false (a.add b t lt) (by simp),y⟩
  change State (before (chain read trim) r) v u at h
  rw [together] at h
  obtain ⟨x,g,rfl⟩ := h
  let e := Seven.Mixer.Op.emit
  let q := Seven.Mixer.contract e g
  let z := packed (before read (before trim r)) x
  have k : State (before trim r) (!v) (run z 54) :=
    ⟨_,q.next,q.legal.final (before trim r)⟩
  obtain ⟨a,w⟩ := travel (n:=66) (f:=bridge) (v:=!v) (w:=!v) bridge_quiet k
  rw [←run_add] at w
  rw [Bool.xor_true]
  refine ⟨?_,w⟩
  intro t lt
  by_cases m : t<54
  · change (Seven.Mixer.mark false).fires
      (run (Decade.start (before trim r) e.schedule 54 x) t) ↔ _
    rw [q.legal.run _ _ (by omega),Seven.Mixer.fires,q.alarm false _ m]
    simp [e,Seven.Mixer.delay]
  refine iff_of_false ?_ (by omega)
  rw [show t=54+(t-54) by omega,run_add]
  exact a _ (by omega)

theorem step (a b : Bool) (h : State (before (phase a b) r) v u) :
    (∀ t<240,watch.fires (run u t) ↔ b=true ∧ (v ^^ a)=false ∧ t=77) ∧
    State r ((v ^^ a) ^^ b) (run u 240) ∧
    State (before (chain (test b) idle) r) (v ^^ a) (run u 60) := by
  rw [phase,together] at h
  obtain ⟨s,x⟩ := write a h
  refine ⟨?_,?_,x⟩
  · rw [together] at x
    obtain ⟨e,y⟩ := probe b x
    have z := (still y).1
    intro t l
    by_cases m : t<60
    · exact iff_of_false (s _ m) (by omega)
    by_cases n : t<180
    · rw [show t=60+(t-60) by omega,run_add,e _ (by omega)]
      rw [show t-60=17 ↔ 60+(t-60)=77 by omega]
    refine iff_of_false ?_ (by omega)
    rw [show t=60+120+(t-180) by omega,run_add,run_add]
    exact z _ (by omega)
  rw [together] at x
  have y := (still (probe b x).2).2
  rw [←run_add,←run_add] at y
  exact y

end Rule30.Quick.Islands
