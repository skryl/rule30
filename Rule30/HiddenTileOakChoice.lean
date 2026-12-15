import Rule30.HiddenTileOakPulse

/-! Unbounded autonomous cold preludes. Each turn consults a
two-cell card. Identity and reversal cards compose by parity. -/
namespace Rule30.HiddenTile.Oak
open Two.Feedback.Five
open Routing.Op (LeftEq)
open Difference.Pivot.Port (Card)
open Ash (period)

def toggle (b : Bool) : Card := ⟨b,!b⟩
def once (k : Nat) : Menu := fun i => toggle (decide (i=k))
def awake (n i : Nat) := decide (n≤i)
def launchAt (n : Nat) := start (once n) false

variable {m : Menu} {x : Row} {n k i : Nat} {s : Bool}

theorem toggle_use (p s : Bool) : (toggle p).use s=(s ^^ p) := by
  cases p <;> cases s <;> rfl

theorem state_once (n s i) : state (once n) s i=(s ^^ decide (n<i)) := by
  induction i with
  | zero => rw [state];simp
  | succ i ih =>
    rw [state,ih,once,toggle_use]
    by_cases e : i=n
    · subst i;simp
    rw [decide_eq_false e,Bool.xor_false,show decide (n<i)=decide (n<i+1) by exact decide_eq_decide.mpr (by omega)]

theorem initial (n : Nat) : Ready (once n) 0 (launchAt n) ∧ launchAt n 0=false :=
  loaded (once n) false

theorem stage (n i : Nat) :
    state (once n) (launchAt n 0) (i+1)=awake n i := by
  rw [(initial n).2,state_once,Bool.false_xor,awake]
  exact decide_eq_decide.mpr (by omega)

theorem observe (n i : Nat) : Spruce.Window (tape (launchAt n) i) (awake n i) := by
  have p := (initial n).1.input i
  rwa [stage] at p

theorem reached (n i : Nat) : marked (launchAt n) i ↔ n≤i := by
  rw [(initial n).1.event,stage,awake,decide_eq_true_eq]

theorem seen (n : Nat) : Signals (run (launchAt n)) (awake n) := by
  have p := (initial n).1.signals
  simp only [stage] at p
  exact p

theorem upstream (n : Nat) :
    let y := launchAt (n+1)
    let z := gate y (n+1)
    ¬marked y n ∧ Cedar.result (tape y n)=false ∧
    z 0=false ∧ z (-4)=true ∧ z (-7)=true ∧
    Maple.select z 0 false=true ∧ Maple.select z 0 true=false ∧
    tape y (n+1) 29=true ∧ marked y (n+1) := by
  have p := (initial (n+1)).1
  have a := p.live (n+1)
  have q : once (n+1) (n+1)=toggle true := by simp [once]
  dsimp only
  rw [p.carry,p.selector,stage,a.card.1,a.card.2,a.selected,a.selected,q,
    (observe (n+1) (n+1)).firstBit,reached,reached]
  simp [awake,toggle,Card.use,Difference.Pivot.answer]

theorem agreeing (n : Nat) (j : Int) (l : -↑(period*n)-4<j) :
    launchAt n j=start (fun _ => toggle false) false j := by
  have same (k d : Nat) (h : k+d=n) :
      ∀ i : Int,-↑(period*d)-4<i → i<0 →
        ground (once n) k i=ground (fun _ => toggle false) k i := by
    induction d generalizing k with
    | zero =>
      intro i hi lt
      have a := ((initial n).1.live k)
      have b := ((loaded (fun _ => toggle false) false).1.live k)
      rw [←a _ lt,←b _ lt,a.covered _ lt,b.covered _ lt,
        cover,cover,Difference.Pivot.Port.paint,Difference.Pivot.Port.paint,
        if_neg (by omega),if_neg (by omega)]
      simp only [Nat.add_zero] at h
      subst k
      have v : i= -1 ∨ i= -2 ∨ i= -3 := by omega
      rcases v with rfl|rfl|rfl <;> simp [once] <;> decide
    | succ d ih =>
      intro i hi lt
      have q : once n k=toggle false := by simp [once,show k≠n by omega]
      rw [ground,ground,Guarded.supply _ _ _ lt,Guarded.supply (stream (fun _ => toggle false)) k _ lt]
      change (turn (once n k)).make _ i=(turn (toggle false)).make _ i
      rw [q]
      have g : Routing.Op.Pins (ground (once n) (k+1)) (period*d+3)
          (ground (fun _ => toggle false) (k+1)) :=
        fun u a b => ih (k+1) (by omega) _ (by omega) b
      exact (turn (toggle false)).preserve g i (by rw [(size _).2];rw [Nat.mul_succ] at hi;omega) lt
  by_cases u : j<0
  · exact ((initial n).1 j u).trans ((same 0 n (by omega) j l u).trans
      (((loaded (fun _ => toggle false) false).1 j u).symm))
  simp [launchAt,start,Guarded.seed,u]

end Rule30.HiddenTile.Oak
