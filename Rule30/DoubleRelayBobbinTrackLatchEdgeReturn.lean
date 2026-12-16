import Rule30.DoubleRelayBobbinTrackLatchEdgeWindow

/-! Each live macro step regenerates the leading frame and its complete
seven-phase runs. These witnesses continue at arbitrarily late times. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Window
open HiddenTile.Ivy.Fifo (Word)
open scoped List
set_option Elab.async false

variable {α : Type} {a : Alphabet α} {c : Controller α} {w : List α} {v p : Word} {H : Prop}

theorem lead {n : Nat} (l : n≤port a false) (r : Linked a c w v) : Z n <+: v := by
  obtain ⟨u,y,j,_,rfl⟩ := r
  have z : Z n <+: headBlock a false (tag a c) := frame_left _ l
  obtain ⟨s,e⟩ := z
  rw [frameWord,core,top,←e,List.append_assoc,List.append_assoc,List.append_assoc]
  exact ⟨_,rfl⟩

theorem advance (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (safe : ∀n,iterateSource (Track.step c) w n≠[] → Ready c (iterateSource (Track.step c) w n))
    (rel : Linked a c w v) (no : ¬Halts (Track.step c) (·=[]) w) (b : Nat) :
    ∃j y u,b≤j ∧ (machine (P a c)).state (false,v) j=(false,u) ∧ Linked a c y u := by
  induction b generalizing w v with
  | zero => exact ⟨0,w,v,Nat.zero_le _,rfl,rel⟩
  | succ b ih =>
    have active : w≠[] := fun e => no ⟨0,e⟩
    have live : kind c w≠.halt :=
      fun e => no ⟨1,by rw [iterateSource,iterateSource,Track.step,e]⟩
    obtain ⟨h,d,_,g⟩ := safety a c ne w v (safe 0 active) rel live
    obtain ⟨j,y,u,l,q,r⟩ := ih (fun i => safe (i+1)) g (fun ⟨i,z⟩ => no ⟨i+1,z⟩)
    exact ⟨h+2+j,y,u,by omega,by rw [Weave.Machine.advance,selected _ _ _ d,q],r⟩

theorem clock_lower (h : Emitter p v H) (i : Nat) :
    i≤Weave.clock (machine p).compile (false,v) i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have g := h.ongoing (Weave.clock (machine p).compile (false,v) i)
    rw [initial,Weave.Machine.reached] at g
    have z := List.length_pos_iff.mpr g
    change 0<(Weave.input ((machine p).state (false,v) i).2).length at z
    rw [Weave.length] at z
    rw [Weave.clock,Weave.cost,Weave.Machine.simulated]
    omega

theorem renew (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (safe : ∀n,iterateSource (Track.step c) w n≠[] → Ready c (iterateSource (Track.step c) w n))
    (rel : Linked a c w v) (no : ¬Halts (Track.step c) (·=[]) w)
    (h : Emitter (P a c) v H) (n : Nat) (l : n≤port a false) (b : Nat) :
    ∃i,b≤i ∧ Boundary (P a c) v i n := by
  obtain ⟨j,y,u,g,e,r⟩ := advance ne safe rel no b
  obtain ⟨x,rfl⟩ := lead l r
  refine ⟨_,Nat.le_trans g (clock_lower h j),x,?_⟩
  rw [initial,Weave.Machine.reached,e]
  rfl

theorem late (t : Duo.Tuned p) (h : Emitter p v H) {n b : Nat}
    (r : ∃i,b≤i ∧ Boundary p v i n) (lit : Bool) (d : Nat) :
    ∃k,b≤k ∧ Run (Duo.pulses p v lit d) lit d n
      (fun j => Duo.arrival p v lit d (k+16+24*j)) := by
  obtain ⟨i,l,g⟩ := r
  exact ⟨_,Nat.le_trans l (Duo.bound p v i),block t h g lit d⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Window

namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Script
open Latch.Script (alphabet controller cells)
open Window (Run)
set_option Elab.async false

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem port_size : 1461≤port alphabet false := by
  decide +kernel

theorem initial_window (lit : Bool) (d : Nat) :
    Run (Duo.pulses P (word q s) lit d) lit d 1461
      (fun j => Duo.arrival P (word q s) lit d (16+24*j)) := by
  have r := start alphabet controller (Bobbin.Script.Deck.present (Bobbin.Script.initial q s))
  obtain ⟨x,u⟩ := Window.lead port_size r
  have b : Window.Boundary P (word q s) 0 1461 := by
    refine ⟨x,?_⟩
    exact congrArg (initial P) u.symm
  exact Window.block tuned (correct q s) b lit d

theorem late_window (no : ¬Halts (Two.step q) (Two.stopped q) s) (lit : Bool) (d b : Nat) :
    ∃k,b≤k ∧ Run (Duo.pulses P (word q s) lit d) lit d 1461
      (fun j => Duo.arrival P (word q s) lit d (k+16+24*j)) := by
  obtain ⟨safe,h⟩ := Bobbin.Script.Deck.correct Bobbin.Script.program (Bobbin.Script.initial q s)
  have y := h.trans (Bobbin.Script.correct q s)
  have r := start alphabet controller (Bobbin.Script.Deck.present (Bobbin.Script.initial q s))
  exact Window.late tuned (correct q s)
    (Window.renew (Bobbin.Script.Deck.nonempty Bobbin.Script.program)
      safe r (fun g => no (y.mp g)) (correct q s) 1461 port_size b) lit d

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Script
