import Rule30.CompassQueueFlareCopy
import Rule30.CompassQueueFlareClosed

/-! The same spacer, strobe, and detector on three ordinary rows.
In the two negative cases even the moving write site goes low at
the marked branch's write time, but the shield rejects it forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Copy
open Pulse (Word)
open CTS (initial next)
open Watched.Control.Motion.Vault (Ray.walk)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
private theorem verified : Rounds.waits Rounds.due 143 (fuel [true])=true := by
  decide +kernel

theorem message (n : Nat) : firstLow (board n [true]) (site n) 143 :=
  Rounds.releaseAt (ready n _) (Rounds.initial n _) verified

theorem sent (n : Nat) : first (board n [true]) (1602+26*n) := by
  rw [show 1602+26*n=11*143+11+flightTime n by unfold flightTime;omega]
  exact (ready n _).time _ |>.mpr ⟨143,message n,rfl⟩

theorem empty (n : Nat) : ¬rings (board n []) :=
  Rounds.silent (ready n []) (Rounds.initial n _) (by decide +kernel)

theorem zero (n : Nat) : ¬rings (board n [false]) :=
  Rounds.silent (ready n [false]) (Rounds.initial n _) (by decide +kernel)

theorem rejected (n : Nat) (w : Word) (a : w=[] ∨ w=[false]) :
    run (board n w) 196 (site n+214)=false ∧
    ¬rings (board n w) ∧ ∀ j, ¬low (board n w) (site n) j := by
  have b : ¬rings (board n w) := by
    rcases a with rfl|rfl
    · exact empty n
    exact zero n
  refine ⟨?_,b,fun j g => b ((ready n w).heard.mpr ⟨j,g⟩)⟩
  have h := (retained n w).run 196 0
  rw [Ruler.frame,show site n+18+↑(0:Nat)+↑(196:Nat)=site n+214 by omega] at h
  rw [h]
  rcases a with rfl|rfl <;> decide +kernel

theorem source (v : Bool) : Halts next target.marked (initial program [v]) ↔ v=true := by
  cases v with
  | true => exact ⟨fun _ => rfl,fun _ => ⟨1,(firstMark 0).2.1⟩⟩
  | false =>
    constructor
    · rintro ⟨k,g⟩
      cases k with
      | zero => exact False.elim (by have e : (0:Nat)=1 := congrArg Fin.val g.1;omega)
      | succ k => exact False.elim (Queue.silent (p:=target)
          (c:=next (initial program [false])) rfl k g)
    intro h;contradiction

theorem localized (n : Nat) (w : Word) (hw : w.length≤1) :
    rings ((code n).row w) ↔ Halts next target.marked (initial program w) := by
  rw [installed]
  cases w with
  | nil =>
    exact ⟨fun r => False.elim (empty n r),fun ⟨m,h⟩ =>
      False.elim (Queue.silent (p:=target) (c:=initial program []) rfl m h)⟩
  | cons v w =>
    have g : w=[] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at hw;omega)
    rw [g,source]
    cases v with
    | true => exact ⟨fun _ => rfl,fun _ => (sent n).rings⟩
    | false => exact ⟨fun r => False.elim (zero n r),fun e => False.elim (by contradiction)⟩

/-- Retaining only tap four and higher cannot encode arbitrary tapes. -/
theorem alias (n : Nat) :
    board n [false,false,true]=board n [false] ∧
    Halts next target.marked (initial program [false,false,true]) ∧
    ¬rings (board n [false,false,true]) := by
  have e : board n [false,false,true]=board n [false] := by
    rw [board,board,show fuel [false,false,true]=fuel [false] by decide +kernel]
  exact ⟨e,⟨3,rfl,rfl⟩,by rw [e];exact zero n⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Copy
