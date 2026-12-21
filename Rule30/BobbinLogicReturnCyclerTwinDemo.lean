import Rule30.BobbinLogicReturnCyclerTwinStation

/-! A complete example of the live-frame test. A move right
preserves the current symbol. The move left returns when the
neighbor is blank. A high neighbor halts. Thus all the supplied
western data return unchanged on the continuing branch.
The head only visits two cells. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Wave
open Action (act below)
open Turing
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 60000

theorem placed (f : Frame) (k i l j x y : Nat) :
    word (tag (adjust f k i l j)) x y=word (tag f) (k*x+i) (l*y+j) := by
  rw [tagWord,adjusted,tagWord]

theorem blank (b r : Bool) :
    passage 7 true (adjust (ask b) 5 (cell r) 5 0)
      (adjust back 25 (5*cell r+cell b) 1 0) := by
  refine given (s:=low) (q:=4) (live:=true) rfl ?_ (fun _ => rfl) ?_
  · exact congrArg List.head? enters.2
  intro x y
  rw [placed,placed,askWord,backWord,Nat.add_zero]
  rw [show 25*x+(5*cell r+cell b)=5*(5*x+cell r)+cell b by omega]
  have z := pass (5*(5*x+cell r)+cell b) y
  exact ⟨z.1,fun _ => congrArg (send 0) z.2⟩

theorem halt (b r : Bool) (f : Frame) :
    passage 7 false (adjust (ask b) 5 (cell r) 5 1) f := by
  refine given (s:=high) (q:=0) (live:=false) rfl ?_ (fun e => nomatch e) ?_
  · exact congrArg List.head? terminal.2
  intro x y
  rw [placed,askWord]
  exact ⟨fail _ _,fun e => nomatch e⟩

theorem left (r v : Bool) :
    passage 7 true (adjust back 5 (cell r) 5 (cell v))
      (adjust (ask r) 1 0 25 (5*cell v+0)) := by
  refine given (s:=low) (q:=4) (live:=true) rfl ?_ (fun _ => rfl) ?_
  · exact congrArg List.head? enters.2
  intro x y
  rw [placed,placed,backWord,askWord,Nat.one_mul,Nat.add_zero,
    show 25*y+(5*cell v+0)=5*(5*y+cell v) by omega]
  have z := play (5*x+cell r)
  exact ⟨z.1,fun _ => (congrArg (send 0) z.2).trans (omitted _ _).flip⟩

def table : Table (Fin 2) := fun s b =>
  if s=0 then some ⟨1,b,false⟩ else if b then none else some ⟨0,false,true⟩

def program : Program (Fin 2) := ⟨5,7,fun s b => if s=0 then ask b else back⟩

theorem accepted : passes table program := by
  refine ⟨by decide,by decide,fun s b => ?_⟩
  rcases (show s=0 ∨ s=1 from (show ∀i : Fin 2,i=0 ∨ i=1 by decide) s) with e|e
  · subst s
    change ∀r v, branch table program 0 b ⟨1,b,false⟩ r v
    intro r v
    cases v
    · exact blank b r
    · exact halt b r (adjust back 25 (5*cell r+cell b) 1 0)
  · subst s
    cases b
    · exact left
    · exact True.intro

theorem simulation (c : Config (Fin 2)) (n : Nat) :
    flagged program (install table program c) 0 n ↔ HaltsBy table c n :=
  unbounded accepted c n

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Wave
