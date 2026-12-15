import Rule30.CompassQueueBinaryClock
import Rule30.CompassQueueFlareFocusPath

/-! Command number, time and the length bound travel together.
No horizon on the number of commands is required. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Binary
open Fast (Clock shape raw)
open Pulse (Word)
open CTS (Program Config initial next halted)
open Flare.Focus (cfg)
open Flare.Focus.Path (state live successor)

def elapsed (p : Program) (w : Word) (i : Nat) :=
  age i (state p w i).tape-age 0 w

variable {p : Program} {w : Word} {i k : Nat} {c : Clock}

theorem reaches (e : c.E=age 0 w) (h : live p w k) :
    (state p w k).phase=Queue.phase p (3*k) ∧
    c.E+elapsed p w k=age k (state p w k).tape ∧
    (state p w k).tape.length≤capacity c (raw p).length k := by
  induction k with
  | zero => exact ⟨rfl,by simp [elapsed,state,iterateSource,initial,e],room e _⟩
  | succ i ih =>
    obtain ⟨v,r,l⟩ := ih (fun j l => h j (by omega))
    have u := h i (by omega)
    obtain ⟨b,y,s⟩ : ∃ b y,state p w i=cfg p (3*i) (b::y) := by
      cases z : state p w i with
      | mk a t =>
        rw [z] at v u
        cases t
        · exact False.elim (u rfl)
        exact ⟨_,_,by rw [cfg,←v]⟩
    rw [s] at r l
    change c.E+elapsed p w i=age i (b::y) at r
    rw [elapsed,successor,s,Flare.Focus.step,show 3*(i+1)=3*i+3 by omega]
    refine ⟨rfl,?_,step p i b y l⟩
    rw [←e]
    change c.E+(_-c.E : Nat)=age (i+1) (y++emit p i b)
    apply Nat.add_sub_of_le
    change c.E ≤ age (i+1) (y++emit p i b)
    rw [←(crossed ..).2]
    omega

theorem move (g : Loaded c p) (e : c.E=age 0 w)
    (h : live p w (i+1)) :
    let n := elapsed p w i
    let s := state p w i
    State c s n ∧ parse c (raw p).length (c.row n) i s.tape=true ∧
    ∃ t,0<t ∧ (∀ d,Move c (shape p) (c.row n) d ↔ d=t) ∧
      n+t=elapsed p w (i+1) ∧ State c (next s) (n+t) := by
  obtain ⟨v,r,l⟩ := reaches (p:=p) (k:=i) e (fun j l => h j (by omega))
  have f := (reaches e h).2.1
  rw [successor] at f
  have z := h i (by omega)
  obtain ⟨b,u,s⟩ : ∃ b u,state p w i=cfg p (3*i) (b::u) := by
    cases a : state p w i with
    | mk y t =>
      rw [a] at v z
      cases t
      · exact False.elim (z rfl)
      exact ⟨_,_,by rw [cfg,←v]⟩
  have a : State c (state p w i) (elapsed p w i) := ⟨i,v,r,l⟩
  dsimp only
  refine ⟨a,(parsed c r l ..).mpr ⟨rfl,rfl⟩,?_⟩
  rw [s,Flare.Focus.step] at f
  rw [s] at r l
  change c.E+elapsed p w i=age i (b::u) at r
  change c.E+elapsed p w (i+1)=age (i+1) (u++emit p i b) at f
  rw [←(crossed ..).2,←r] at f
  have z := rawMove c g r l
  exact ⟨_,(crossed ..).1,z,by omega,((transition c g a).2 _ ((z _).mpr rfl)).2⟩

theorem earlier (g : Loaded c p) (e : c.E=age 0 w)
    (h : live p w k) (l : i<k) : elapsed p w i<elapsed p w k := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨_,_,_,_,_,_,_⟩ := move g e h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|rfl
    · have z := ih (fun j v => h j (by omega)) r
      omega
    omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Binary
