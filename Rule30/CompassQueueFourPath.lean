import Rule30.CompassQueueFourClock
import Rule30.CompassQueueFlareFocusPath

/-! Exact time of every actual command in the radix-four encoding.
Continuation is needed only up to the command in question. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Four
open Fast (Clock shape)
open Pulse (Word)
open CTS (Program Config initial next halted)
open Flare.Focus (cfg)
open Flare.Focus.Path (state live successor)

def elapsed (p : Program) (w : Word) (i : Nat) :=
  age i (state p w i).tape-age 0 w

variable {p : Program} {w : Word} {i k : Nat} {c : Clock}

theorem reaches (h : live p w k) :
    (state p w k).phase=Queue.phase p (3*k) ∧
    age 0 w+elapsed p w k=age k (state p w k).tape := by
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
    change age 0 w+elapsed p w i=age i (b::u) at r
    rw [elapsed,successor,s,Flare.Focus.step,show 3*(i+1)=3*i+3 by omega]
    refine ⟨rfl,?_⟩
    change age 0 w+(_-age 0 w : Nat)=age (i+1) (u++emit p i b)
    apply Nat.add_sub_of_le
    change age 0 w ≤ age (i+1) (u++emit p i b)
    rw [←(crossed ..).2]
    omega

theorem move (g : c.Loaded p) (e : c.E=age 0 w)
    (h : live p w (i+1)) :
    let n := elapsed p w i
    let s := state p w i
    State c s n ∧ parse c (c.row n) i s.tape=true ∧
    ∃ t,0<t ∧ (∀ d,Move c (shape p) (c.row n) d ↔ d=t) ∧
      n+t=elapsed p w (i+1) ∧ State c (next s) (n+t) := by
  obtain ⟨v,r⟩ := reaches (p:=p) (w:=w) (k:=i) (fun j l => h j (by omega))
  rw [←e] at r
  have f := (reaches h).2
  rw [←e,successor] at f
  have z := h i (by omega)
  obtain ⟨b,u,s⟩ : ∃ b u,state p w i=cfg p (3*i) (b::u) := by
    cases a : state p w i with
    | mk y l =>
      rw [a] at v z
      cases l
      · exact False.elim (z rfl)
      exact ⟨_,_,by rw [cfg,←v]⟩
  have a : State c (state p w i) (elapsed p w i) := ⟨i,v,r⟩
  dsimp only
  refine ⟨a,(parsed c r ..).mpr ⟨rfl,rfl⟩,?_⟩
  rw [s,Flare.Focus.step] at f
  rw [s] at r
  change c.E+elapsed p w i=age i (b::u) at r
  change c.E+elapsed p w (i+1)=age (i+1) (u++emit p i b) at f
  rw [←(crossed ..).2,←r] at f
  have z := rawMove c g r
  exact ⟨_,(crossed ..).1,z,by omega,((transition c g a).2 _ ((z _).mpr rfl)).2⟩

theorem earlier (g : c.Loaded p) (e : c.E=age 0 w)
    (h : live p w k) (l : i<k) : elapsed p w i<elapsed p w k := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨_,_,_,_,_,_,_⟩ := move g e h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|rfl
    · have z := ih (fun j v => h j (by omega)) r
      omega
    omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Four
