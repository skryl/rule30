import Rule30.DoubleRelayWatchAlarm

/-!
A two-counter program with infinitely many halting and nonhalting inputs.
Two alternating Y instructions have distinct zero exits. Exactly one
exit enables DECJZ X, the other preserves X and enters the quiet loop.
-/
namespace Rule30.Two.Feedback.Five.Watch

inductive PC where
  | first | second | test | spin | halt
  deriving DecidableEq, Repr

def code : PC → Instr PC
  | .first => .decY .second .test
  | .second => .decY .first .spin
  | .test => .decX .spin .halt
  | .spin => .decY .spin .spin
  | .halt => .halt

def first (a b : Nat) : Config PC := ⟨.first,a,b⟩
def count (b : Nat) := 2*(b/2)+1
def parity (b : Nat) := decide (b%2=0)

def active (a : Nat) (q : Bool) : Nat → Config PC
  | 0 => ⟨if q then .test else .second,a,0⟩
  | i+1 => ⟨if i%2=0 then .first else .second,a,i+(!q).toNat⟩

def final (a : Nat) (q : Bool) : Config PC :=
  ⟨if q && decide (a=0) then .halt else .spin,a-q.toNat,0⟩

variable (a b n : Nat) (q : Bool)

theorem beginAt : active a (parity b) (count b)=first a b := by
  unfold count parity
  rw [active,if_pos (by omega)]
  congr 1
  rcases (show b%2=0 ∨ b%2=1 by omega) with h|h <;> simp [first,h] <;> omega

theorem working : ¬stopped code (active a q n) := by
  cases n <;> simp only [stopped,active] <;> split <;> simp [code]

theorem decrement : step code (active a q (n+1))=active a q n := by
  cases n with
  | zero => cases q <;> rfl
  | succ n =>
    by_cases e : n%2=0
    · have p : (n+1)%2≠0 := by omega
      simp [active,e,p,step,code,show n+1+(!q).toNat≠0 by omega]
      omega
    have p : (n+1)%2=0 := by omega
    simp [active,e,p,step,code,show n+1+(!q).toNat≠0 by omega]
    omega

theorem decideX : step code (active a q 0)=final a q := by
  cases q <;> cases a <;> rfl

theorem stay : step code (final a q)=final a q := by
  cases q <;> cases a <;> rfl

theorem accept : stopped code (final a q) ↔ q=true ∧ a=0 := by
  cases q <;> cases a <;> simp [stopped,code,final]

namespace Layout

def spend (c : Layout) := 13*c.width+1
def seed (c : Layout) (a b : Nat) := c.board a (parity b) (count b)

inductive Live (c : Layout) : Config PC → Row → Prop
  | here {a q n} (fit : a<2^c.width) (ok : n≤c.capacity) :
    Live c (active a q n) (c.board a q n)
  | done {a q t} (fit : a<2^c.width) (enough : c.spend≤t)
      (last : q=true → a=0 → t=c.spend) :
    Live c (final a q) (run (c.board a q 0) t)

variable {c : Layout} {z : Config PC} {x : Row}

theorem Live.finish (h : c.Live z x) (e : stopped code z) : detector.eventually x := by
  cases h with
  | here => exact False.elim (working _ _ _ e)
  | @done a q t fit enough last =>
    obtain ⟨rfl,rfl⟩ := (accept ..).mp e
    have g := last rfl rfl
    refine ⟨c.date 0-t,?_⟩
    rw [← run_add,c.pulse true fit _ (Nat.zero_le _)]
    exact ⟨by unfold date;unfold spend at g;omega,rfl,rfl⟩

theorem Live.advance (h : c.Live z x) (e : ¬stopped code z) :
    ∃ k : Nat, 0<k ∧ c.Live (step code z) (run x k) ∧
      ∀ i, i<k → ¬detector.fires (run x i) := by
  cases h with
  | @here a q n fit ok =>
    cases n with
    | zero =>
      refine ⟨c.spend,by unfold spend;omega,?_,?_⟩
      · rw [decideX]
        exact .done fit (Nat.le_refl _) (by intros;rfl)
      intro i p w
      have g := ((c.pulse q fit 0 ok i).mp w).1
      unfold spend at p
      unfold date at g
      omega
    | succ n =>
      refine ⟨c.beat,c.positive,?_,?_⟩
      · rw [decrement,c.next];exact .here fit (by omega)
      intro i p w
      have g := ((c.pulse q fit (n+1) ok i).mp w).1
      rw [date,sum,one] at g
      omega
  | @done a q t fit enough last =>
    have quiet (u : Nat) : ¬detector.fires (run (c.board a q 0) u) := by
      intro w
      exact e ((accept ..).mpr (((c.pulse q fit 0 (Nat.zero_le _) u).mp w).2))
    refine ⟨1,by decide,?_,?_⟩
    · rw [stay,← run_add]
      exact .done fit (by omega) (fun h g => False.elim (e ((accept ..).mpr ⟨h,g⟩)))
    intro i _
    rw [← run_add]
    exact quiet _

def simulation (c : Layout) : Realizes code detector where
  Rel := c.Live
  finish := Live.finish
  advance := Live.advance

theorem init (fit : a<2^c.width) (ok : count b≤c.capacity) :
    c.simulation.Rel (first a b) (c.seed a b) := by
  rw [← beginAt]
  exact Live.here fit ok

theorem report (fit : a<2^c.width) (ok : count b≤c.capacity) (u : Nat) :
    detector.fires (run (c.seed a b) u) ↔
      u=c.date (count b) ∧ b%2=0 ∧ a=0 := by
  rw [seed,c.pulse _ fit _ ok,parity,decide_eq_true_eq]

theorem coupled (fit : a<2^c.width) (ok : count b≤c.capacity) :
    (Halts (step code) (stopped code) (first a b) ↔ detector.eventually (c.seed a b)) ∧
    (detector.eventually (c.seed a b) ↔ b%2=0 ∧ a=0) := by
  refine ⟨c.simulation.correct (init a b fit ok),?_⟩
  simp [Detector.eventually,report a b fit ok]

end Layout
end Rule30.Two.Feedback.Five.Watch
