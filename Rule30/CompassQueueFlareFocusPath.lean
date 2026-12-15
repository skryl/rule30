import Rule30.CompassQueueFlareFocusAny

/-! A path to any supplied launch count, including later
generations. Continuing source states are required only before
the selected step. All moves use one and the same Queue clock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path
open Fast (Clock shape)
open Pulse (Word)
open CTS (Program Config initial next halted)

def state (p : Program) (w : Word) (i : Nat) := iterateSource next (initial p w) i
def elapsed (p : Program) (w : Word) (i : Nat) :=
  launch (3*i) (state p w i).tape-launch 0 w
def live (p : Program) (w : Word) (k : Nat) := ∀ i<k,¬halted (state p w i)

variable {p : Program} {w : Word} {i k : Nat} {c : Clock}

theorem plus {p : Program} (s : Config p) (u v : Nat) :
    iterateSource next s (u+v)=iterateSource next (iterateSource next s u) v := by
  induction u generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ u ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem successor (p : Program) (w : Word) (i : Nat) :
    state p w (i+1)=next (state p w i) := plus _ i 1

theorem reaches (h : live p w k) :
    (state p w k).phase=Queue.phase p (3*k) ∧
    launch 0 w+elapsed p w k=launch (3*k) (state p w k).tape := by
  induction k with
  | zero => exact ⟨rfl,by simp [elapsed,state,iterateSource,initial]⟩
  | succ i ih =>
    obtain ⟨v,r⟩ := ih (fun j l => h j (by omega))
    have e := h i (by omega)
    obtain ⟨b,u,s⟩ : ∃ b u,state p w i=cfg p (3*i) (b::u) := by
      cases z : state p w i with
      | mk a l =>
        rw [z] at v e
        cases l
        · exact False.elim (e rfl)
        exact ⟨_,_,by rw [cfg,←v]⟩
    rw [s] at r
    change launch 0 w+elapsed p w i=launch (3*i) (b::u) at r
    rw [elapsed,successor,s,step,show 3*(i+1)=3*i+3 by omega]
    refine ⟨rfl,?_⟩
    change launch 0 w+(_-launch 0 w : Nat)=launch (3*i+3) (u++production p (3*i) b)
    apply Nat.add_sub_of_le
    change launch 0 w ≤ launch (3*i+3) (u++production p (3*i) b)
    rw [←(crossed ..).2]
    omega

theorem move (g : c.Loaded p) (e : c.E=launch 0 w)
    (h : live p w (i+1)) :
    let n := elapsed p w i
    let s := state p w i
    c.State s n ∧ c.parse (c.row n) (3*i) s.tape=true ∧
    ∃ t,0<t ∧ (∀ d,c.RawMove (shape p) (c.row n) d ↔ d=t) ∧
      n+t=elapsed p w (i+1) ∧ c.State (next s) (n+t) := by
  obtain ⟨v,r⟩ := reaches (p:=p) (w:=w) (k:=i) (fun j l => h j (by omega))
  rw [←e] at r
  have f := (reaches h).2
  rw [←e,successor,show 3*(i+1)=3*i+3 by omega] at f
  have z := h i (by omega)
  obtain ⟨b,u,s⟩ : ∃ b u,state p w i=cfg p (3*i) (b::u) := by
    cases a : state p w i with
    | mk y l =>
      rw [a] at v z
      cases l
      · exact False.elim (z rfl)
      exact ⟨_,_,by rw [cfg,←v]⟩
  have a : c.State (state p w i) (elapsed p w i) := ⟨3*i,v,r⟩
  dsimp only
  refine ⟨a,(c.parsed r ..).mpr ⟨rfl,rfl⟩,?_⟩
  rw [s,step] at f
  rw [s] at r
  change c.E+elapsed p w i=launch (3*i) (b::u) at r
  change c.E+elapsed p w (i+1)=launch (3*i+3) (u++production p (3*i) b) at f
  rw [←(crossed ..).2,←r] at f
  have z := c.rawMove g r
  exact ⟨_,(crossed ..).1,z,by omega,((c.rawTransition g a).2 _ ((z _).mpr rfl)).2⟩

theorem earlier (g : c.Loaded p) (e : c.E=launch 0 w)
    (h : live p w k) (l : i<k) : elapsed p w i<elapsed p w k := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨_,_,_,_,_,_,_⟩ := move g e h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|rfl
    · have z := ih (fun j v => h j (by omega)) r
      omega
    omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path
