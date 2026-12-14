import Rule30.ClockFourData

namespace Rule30.ClockFour
open Packet Channel

def dwell (n : Nat) := List.replicate n spacer

theorem dwell_ok (q : Phase) (n : Nat) :
    Pass (dwell n) (clock q) (clock (advance q n)) (12*n) := by
  induction n generalizing q with
  | zero =>
    rw [show advance q 0 = q by decide +revert]
    exact Pass.nil
  | succ n ih =>
    rw [show dwell (n+1) = spacer :: dwell n by simp [dwell,List.replicate_succ],
        Nat.mul_succ,Nat.add_comm (12*n),show advance q (n+1) = advance (advance q 1) n by
          apply Fin.ext; simp only [advance]; omega]
    exact (inc_ok q).pass.comp (ih _)

theorem dwell_width (n : Nat) : span (dwell n) = 20*n := by
  unfold dwell
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,span,ih,show spacer.len = 20 by rfl]
    omega

def hit (q : Phase) (n : Nat) := yes (advance q n)

theorem test_zero (q : Phase) (n : Nat) :
    hit q (n+2) = decide ((q.val+n)%4 = 0) := by
  simp [hit,advance,yes,Fin.ext_iff]
  omega

theorem sample (q : Phase) (n : Nat) :
    Pass (dwell n++[read]) (clock q) (result (hit q n)) (12*n+912) :=
  (dwell_ok q n).comp (read_ok _).pass

variable {x : Row} {j : Int} {q : Phase} {u : List Token} {b : Bool}

theorem receive (h : Ready x j (result b) u) :
    x (j+8) = b ∧ Ready x j ⟨16,trit.state (if b then 1 else 0)⟩ u := by
  have hi : 16 ≤ (result b).len := by cases b <;> decide
  exact ⟨(h.reg 8 (by omega)).symm.trans (output b).2.1,
    h.tape,h.reg.replace hi (output b).1⟩

/-- Waiting two extra B tiles makes the test succeed on residue 0. -/
theorem first (n : Nat) (h : Ready x j (clock q) (dwell (n+2)++[read]++u)) :
    run x (12*n+936) (j-8*↑n-278) = decide ((q.val+n)%4 = 0) := by
  have r := (receive ((sample q (n+2)).run h)).1
  rw [span_append,dwell_width,show span [read] = 1182 by rfl,test_zero,
      show 12*(n+2)+912 = 12*n+936 by omega,
      show j+↑(12*n+936)-↑(20*(n+2)+1182)+8 = j-8*↑n-278 by omega] at r
  exact r

structure Command where
  wait : Nat
  timed : Bool

def send (c : Command) := (dwell c.wait ++ [read]) ++ [if c.timed then conditional else write]

def latency (timed b : Bool) : Nat :=
  if timed then (if b then 828 else 804) else 864

def reload (timed b : Bool) : Phase :=
  if timed then (if b then 2 else 1) else even b

def act (q : Phase) (c : Command) := reload c.timed (hit q c.wait)
def time (q : Phase) (c : Command) := 12*c.wait+912+latency c.timed (hit q c.wait)

theorem put (timed b : Bool) : Pass [if timed then conditional else write]
    (result b) (clock (reload timed b)) (latency timed b) := by
  cases timed
  · exact (write_ok b).pass
  · cases b
    · exact (branch_ok false).pass
    · exact (branch_ok true).pass

theorem exec (q : Phase) (c : Command) :
    Pass (send c) (clock q) (clock (act q c)) (time q c) :=
  (sample q c.wait).comp (put c.timed _)

def elapsed (q : Phase) : List Command → Nat
  | [] => 0
  | c::cs => time q c + elapsed (act q c) cs

theorem program (q : Phase) (cs : List Command) :
    Pass (cs.flatMap send) (clock q) (clock (cs.foldl act q)) (elapsed q cs) := by
  induction cs generalizing q with
  | nil => exact Pass.nil
  | cons c cs ih => exact (exec q c).comp (ih _)

def pair := [read,write]

theorem hold (b : Bool) :
    Pass pair (clock (even b)) (clock (even b)) 1776 := by
  cases b
  · exact (read_ok 0).pass.comp (write_ok false).pass
  · exact (read_ok 2).pass.comp (write_ok true).pass

theorem switch (b : Bool) :
    Pass pair ((clock (even b)).flip 124) (clock (even (!b))) 1776 :=
  (edit_ok b).pass.comp (write_ok _).pass

def seed (b : Bool) := cyclic 0 (clock (even b)) pair

theorem backgrounds (b : Bool) :
    (∀ i < 0, seed b (i-2586) = seed b i) ∧ ∀ i ≥ 230, seed b i = false :=
  cyclic_tails _ _ _

theorem init (b : Bool) : Endless (seed b) 0 (clock (even b)) pair :=
  endless _ _ (by decide)

theorem cycle (h : Endless x j (clock (even b)) pair) (k : Nat) :
    Endless (run x (1776*k)) (j-810*↑k) (clock (even b)) pair := by
  have z := h.circuit (hold b) k
  rwa [show span pair = 2586 by rfl, show j+↑(1776*k)-↑(2586*k) = j-810*↑k by omega] at z

theorem see (h : Endless x j (clock (even b)) pair) :
    x (j+124) = b ∧ run x 912 (j-262) = b := by
  have after := (receive ((h 1).next (read_ok _))).1
  rw [show j+↑(12*76:Nat)-↑read.len+8 = j-262 by rw [show read.len=1182 by rfl]; omega,
      show yes (even b) = b by cases b <;> decide] at after
  exact ⟨((h 0).reg 124 (by change 124 < 230; decide)).symm.trans (output b).2.2,after⟩

theorem flip_read (h : Endless x j (clock (even b)) pair) :
    run (flipAt x (j+124)) 912 (j-262) = !b := by
  have z := (receive ((h.flip 124 1).next (edit_ok b))).1
  rwa [show j+↑(12*76:Nat)-↑read.len+8 = j-262 by rw [show read.len=1182 by rfl]; omega] at z

/-- One physical intervention suffices in either direction. At every
later pass the expanded register and its readout trit both retain it. -/
theorem retention (h : Endless x j (clock (even b)) pair) (k : Nat) :
    let y := flipAt x (j+124)
    let t := 1776*(k+1)
    let i := j-810*↑(k+1)
    run x t (i+124) = b ∧ run y t (i+124) = !b ∧
    run x (t+912) (i-262) = b ∧ run y (t+912) (i-262) = !b := by
  have start := (h.flip 124).next (switch b)
  have other := cycle start k
  rw [← run_add,show 1776+1776*k = 1776*(k+1) by omega,
    show span pair = 2586 by rfl,
    show j+↑(1776:Nat)-↑(2586:Nat)-810*↑k = j-810*↑(k+1) by omega] at other
  dsimp only
  rw [run_add x _ 912,run_add (flipAt _ _) _ 912]
  have left := see (cycle h (k+1))
  have right := see other
  exact ⟨left.1,right.1,left.2,right.2⟩

end Rule30.ClockFour
