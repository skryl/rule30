import Rule30.QuickLibrarySteerSwitchStep

namespace Rule30.Quick.Seven.Library.Steer.Switch
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Duet (Send First flight)

/-! Future command preparation can move east below this
two-site seam. Its history is independent of both the current
instruction and the current register. -/

def safe (n a t : Nat) := decide (60+2*t≤n) || Cone.test n a t 60

theorem safe_window {n a t : Nat} {x : Row} {j : Int} (h : Has x j n a)
    (g : safe n a t=true) : Has (run x t) (j+↑t) 60 (evolve a t) := by
  rw [safe,Bool.or_eq_true,decide_eq_true_eq] at g
  exact g.elim (h.after t) (Cone.sound h)

def right (o : Op) (s : Bool) (i t : Nat) :=
  (nodes o s i).2.all fun z =>
    safe (nodes o s i).1 z t &&
    decide ((evolve z t).testBit 58=base (-113-24*↑(start o s i+t:Nat)) ∧
      (evolve z t).testBit 59=base (-112-24*↑(start o s i+t:Nat)))

set_option maxHeartbeats 32000000 in
theorem proper (o : Op) (s : Bool) :
    ∀i : Fin (count o s),∀t : Fin (start o s (i.val+1)-start o s i.val),
      right o s i.val t.val=true := by
  cases o <;> cases s <;> decide +kernel

variable {x : Row} {j : Int} {o : Op} {s : Bool}

theorem between (o : Op) (s : Bool) (t : Nat) (l : t<81) :
    ∃i<count o s,start o s i≤t ∧ t<start o s (i+1) := by
  suffices ∀n≤count o s,t<start o s n →
      ∃i<count o s,start o s i≤t ∧ t<start o s (i+1) from
    this _ (Nat.le_refl _) (by rw [(last o s).1];exact l)
  intro n
  induction n with
  | zero => intro _ q;rw [(shape o s).1] at q;omega
  | succ n ih =>
    intro u q
    by_cases a : t<start o s n
    · exact ih (by omega) a
    exact ⟨n,u,by omega,q⟩

theorem Stage.seam (h : Stage x j o s) (t : Nat) (l : t<81) :
    run x t (j-113+↑t)=run (wall j) t (j-113+↑t) ∧
      run x t (j-112+↑t)=run (wall j) t (j-112+↑t) := by
  obtain ⟨i,u,a,b⟩ := between o s t l
  obtain ⟨z,m,v⟩ := h.chain i (by omega)
  let d := t-start o s i
  have y : start o s i+d=t := by unfold d;omega
  have r : right o s i d=true := proper o s ⟨i,u⟩ ⟨d,by dsimp;omega⟩
  rw [right,List.all_eq_true] at r
  have g := r z m
  rw [Bool.and_eq_true,decide_eq_true_eq,y] at g
  have w := safe_window v g.1
  have p := w 58 (by decide)
  have q := w 59 (by decide)
  rw [←run_add,y,g.2.1,
    show j-171+↑(start o s i)+↑d+↑(58:Nat)=j-113+↑t by omega] at p
  rw [←run_add,y,g.2.2,
    show j-171+↑(start o s i)+↑d+↑(59:Nat)=j-112+↑t by omega] at q
  rw [←p,←q,run_wall,wall,wall]
  constructor <;> congr 1 <;> omega

end Rule30.Quick.Seven.Library.Steer.Switch
