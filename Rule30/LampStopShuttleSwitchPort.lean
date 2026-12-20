import Rule30.LampStopShuttleSwitchResult

/-!
Read the existing 32-cell aperture anywhere along a live segment,
including a segment restarted at a changed register. All later cards
and the register phase depend only on the live invariant.
-/
namespace Rule30.LampStop.Shuttle.Switch
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 3800

def read (x : Row) (m : Nat) := pick (fun i => x (origin m-326+↑i.val))
def issue (s : Fin 3) := if s=2 then Weave.input payload else []
def pair (y : Nat → Row) (m : Nat) := read (y 1512) (m-7) ++ read (y 3240) (m-15)
def shift (y : Nat → Row) (t : Nat) := fun r => y (t+r)
def cards (y : Nat → Row) (m : Nat) : Nat → Word
  | 0 => []
  | n+1 => pair y m ++ cards (shift y 3456) (m-16) n
def display (y : Nat → Row) (m l : Nat) : Window.Config :=
  ⟨Weave.slot (y (3456*l) (origin (m-16*l)+8)),cards y m l⟩
def usual (p b : Bool) (k : Nat) := trit.execute (stateBit p) ((entry b).take k)
def give (p b : Bool) := issue (usual p b 7) ++ issue (usual p b 15)

variable {x : Row} {u v : Commands} {s : Fin 3} {p b : Bool} {w : Word}

theorem Live.reg (h : Live x s u) : Has x (origin u.length) 16 (trit.state s) := by
  obtain ⟨y,a,d⟩ := h.copy
  intro i l
  rw [a _ (by unfold origin;omega)]
  exact d.reg i l

theorem Live.quiet (h : Live x s u) (t : Nat) (l : t<216*u.length) :
    ¬pulse.fires (run x t) := by
  obtain ⟨y,a,d⟩ := h.copy
  exact waiting h.control a (approaches _ d) l

theorem Live.look (h : Live x s u) (l : 0<u.length) : read x u.length=issue s := by
  obtain ⟨y,a,d⟩ := h.copy
  let c := future u 0
  have b : Has x (origin u.length-326) 326 (trit.command c) := by
    intro i v
    rw [a _ (by unfold origin;omega),show origin u.length-326=trit.start (origin u.length) 0 by
      change _=origin u.length-326*(0+1);omega]
    exact d.tape 0 i v
  have q := b.append (b:=trit.state s) (m:=16) (by
    rw [show origin u.length-326+↑(326:Nat)=origin u.length by omega]
    exact h.reg)
  have chart : ∀ c s : Fin 3,
      pick (fun i => (Plan.Packed.join 1 326 (trit.command c) (trit.state s)).testBit i.val)=
        issue s := by decide +kernel
  rw [read,←chart c]
  exact congrArg pick (funext fun i => (q i.val i.isLt).symm)

theorem Live.viewAt (h : Live x s (u++v)) (k : Nat) (l : k<u.length) :
    read (run x (216*k)) (u.length+v.length-k)=issue (trit.execute s (u.take k)) := by
  have a : Live x s (u.take k++(u.drop k++v)) := by
    rw [←List.append_assoc,List.take_append_drop];exact h
  have q := a.skip.look (by rw [List.length_append,List.length_drop];omega)
  rw [List.length_append,List.length_drop,List.length_take,Nat.min_eq_left (by omega),
      show u.length-k+v.length=u.length+v.length-k by omega] at q
  exact q

theorem span (b : Bool) : (entry b).length=16 := by cases b <;> rfl

theorem Live.showPair (h : Live x (stateBit p) (entry b++u)) :
    pair (run x) (16+u.length)=give p b := by
  have a := h.viewAt 7 (by rw [span];decide)
  have g := h.viewAt 15 (by rw [span];decide)
  rw [span] at a g
  rw [pair,give,usual,usual,show 1512=216*7 by decide,show 3240=216*15 by decide,a,g]

theorem stepShift (x : Row) (t : Nat) : shift (run x) t=run (run x t) := by
  funext i
  exact run_add x t i

theorem trail (x : Row) (m k l : Nat) :
    cards (run (run x (216*k))) (m-k) l=late x m k (2*l) := by
  induction l generalizing k with
  | zero => rfl
  | succ l ih =>
    rw [cards,stepShift,←run_add x _ 3456,show 216*k+3456=216*(k+8+8) by omega,
      Nat.sub_sub,show k+16=k+8+8 by omega,ih,Nat.mul_succ,late,late,←List.append_assoc]
    unfold pair panel read Loom.center
    rw [←run_add x _ 1512,←run_add x _ 3240,
      show 216*k+1512=216*(k+7) by omega,show 216*k+3240=216*(k+8+7) by omega,
      Nat.sub_sub,Nat.sub_sub,show k+15=k+8+7 by omega]

theorem original (x : Row) (m l : Nat) : display (run x) m (l+1)=final x m l := by
  have a := trail x m 0 (l+1)
  rw [Nat.sub_zero,run] at a
  rw [display,final,a,Loom.sample,Loom.center,
    show 3456*(l+1)=216*(16*(l+1)) by omega]

end Rule30.LampStop.Shuttle.Switch
