import Rule30.ForwardLoomGlassLater

/-! The two consecutive ordinary Rule 30 sites end at the actual head
tap. No phase, polarity or other auxiliary bit is supplied to the local
test. The address and time remain parameters of this statement. -/
namespace Rule30.ForwardLoom.Glass
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (live elapsed state reaches)
open Rotor.Front.Pair.Compass.Pulse (Word)

def signal (r : Int) : Detector := ⟨r-1,[true,true],by decide⟩

theorem literalPair (x : Row) (r : Int) :
    (signal r).fires x ↔ lit x r := by
  constructor
  · intro h
    have a := h ⟨0,by change 0<2;decide⟩
    have b := h ⟨1,by change 1<2;decide⟩
    change x (r-1+↑(0:Nat))=true at a
    change x (r-1+↑(1:Nat))=true at b
    rw [show r-1+↑(1:Nat)=r by omega] at b
    exact ⟨b,by simpa using a⟩
  intro h j
  have u : j.val<2 := j.isLt
  obtain v|v : j.val=0 ∨ j.val=1 := by omega
  · rw [show j=⟨0,by change 0<2;decide⟩ from Fin.ext v]
    change x (r-1+↑(0:Nat))=true
    simpa using h.2
  rw [show j=⟨1,by change 1<2;decide⟩ from Fin.ext v]
  change x (r-1+↑(1:Nat))=true
  rw [show r-1+↑(1:Nat)=r by omega]
  exact h.1

variable (p : Plan.Target) (w : Word) {i : Nat} {c : Clock}

def time (p : Plan.Target) (c : Clock) (w : Word) (i : Nat) :=
  c.P*elapsed p.prog w i

theorem actual (h : Local (mark p) c i) (e : c.E=launch 0 w)
    (a : live p.prog w i) {b : Bool} {v : Word} (g : (state p.prog w i).tape=b::v) :
    let t := time p c w i
    let r := slot c i+↑t
    run c.x t r=b ∧ ((signal r).fires (run c.x t) ↔ p.marked (state p.prog w i)) := by
  obtain ⟨z,d⟩ := reaches a
  rw [←e,g] at d
  have u := h.physical d
  refine ⟨congrArg Prod.fst u,?_⟩
  rw [literalPair,pattern,time,u]
  change _ ↔ _=p.mark ∧ _=some true
  rw [g,z]
  simp [mark,and_comm]

theorem allCommands (a : live p.prog w i) {b : Bool} {v : Word}
    (g : (state p.prog w i).tape=b::v) :
    let c := infinite p.prog (mark p) w
    let t := time p c w i
    let r := slot c i+↑t
    run c.x t r=b ∧ ((signal r).fires (run c.x t) ↔ p.marked (state p.prog w i)) :=
  actual p w (unlimited p.prog (mark p) w i) rfl a g

theorem finiteCommands (n : Nat) (l : i≤n) (a : live p.prog w i) {b : Bool} {v : Word}
    (g : (state p.prog w i).tape=b::v) :
    let c := ref p.prog (mark p) n
    let t := time p c w i
    let r := slot c i+↑t
    let x := run ((code p.prog (mark p) n).row w) t
    x r=b ∧ ((signal r).fires x ↔ p.marked (state p.prog w i)) := by
  have u := actual p w (installed p.prog (mark p) n w l) rfl a g
  dsimp only [time] at u ⊢
  rw [clock,(panel p.prog (mark p) n).locationAt n (launch 0 w) l] at u
  rw [encoded]
  exact u

end Rule30.ForwardLoom.Glass
