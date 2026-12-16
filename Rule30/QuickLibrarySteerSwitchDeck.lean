import Rule30.QuickLibrarySteerSwitchSeam

namespace Rule30.Quick.Seven.Library.Steer.Switch
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Duet (Send First flight)

/-! The installer only reads the instruction list. It never
uses the current data bit, an output bit or a running truth table. -/

def splice (q : Int) (a b : Row) : Row := fun i => if i≤q then a i else b i

theorem splice_step {q : Int} {a b : Row} (u : a (q+1)=b (q+1)) (v : a (q+2)=b (q+2)) :
    Rule30.step (splice q a b)=splice (q+1) (Rule30.step a) (Rule30.step b) := by
  have l (i : Int) (g : i≤q+2) : splice q a b i=a i := by
    rw [splice]
    split
    · rfl
    rcases (by omega : i=q+1 ∨ i=q+2) with h|h
    · rw [h,u]
    rw [h,v]
  have h (i : Int) (g : q<i) : splice q a b i=b i := if_neg (by omega)
  funext i
  by_cases z : i≤q+1
  · change _=if i≤q+1 then _ else _
    rw [if_pos z,Rule30.step,l _ (by omega),l _ (by omega),l _ (by omega)]
    rfl
  change _=if i≤q+1 then _ else _
  rw [if_neg z,Rule30.step,h _ (by omega),h _ (by omega),h _ (by omega)]
  rfl

def preload (j : Int) (y : Row) := Back.repair (wall j) 81 (j-33) y

def deck (j : Int) : List Op → Row
  | [] => wall j
  | o::v => splice (j-114) (preload j (deck (j-30) v)) (stencil j o)

theorem upper (j : Int) (v : List Op) (i : Int) (l : j-3<i) : deck j v i=wall j i := by
  cases v with
  | nil => rfl
  | cons o v => rw [deck,splice,if_neg (by omega),stencil,if_neg (by omega)]

theorem restore (j : Int) (v : List Op) (i : Int) (l : j-33<i) :
    deck (j-30) v i=run (wall j) 81 i := by
  rw [aligns,upper _ _ _ (by omega)]

theorem west (v : List Op) (j i : Int) (l : i<j-3432*↑v.length) :
    deck j v i=wall j i := by
  induction v generalizing j i with
  | nil => rfl
  | cons o v ih =>
    rw [List.length_cons] at l
    rw [deck,splice,if_pos (by omega),preload,
      Back.lower (restore j v) (ih (j-30)) i (by omega)]
    unfold wall base;congr 2;omega

variable {x : Row} {j : Int} {o : Op} {s : Bool}

theorem Stage.overlay (h : Stage x j o s) (v : List Op) (t : Nat) (l : t≤81) :
    run (splice (j-114) (preload j (deck (j-30) v)) x) t=
      splice (j-114+↑t) (run (preload j (deck (j-30) v)) t) (run x t) := by
  induction t with
  | zero => rw [Int.natCast_zero,Int.add_zero];rfl
  | succ t ih =>
    obtain ⟨a,b⟩ := h.seam t l
    have u := (Back.restore (restore j v)).2 t (by omega)
    rw [run,ih (by omega),run,run,show j-114+↑(t+1:Nat)=j-114+↑t+1 by omega]
    apply splice_step
    · rw [preload,u _ (by omega),show j-114+↑t+1=j-113+↑t by omega,a]
    rw [preload,u _ (by omega),show j-114+↑t+2=j-112+↑t by omega,b]

theorem Stage.transfer (h : Stage x j o s) (v : List Op) :
    run (splice (j-114) (preload j (deck (j-30) v)) x) 81=
      splice (j-33) (deck (j-30) v) (run x 81) := by
  rw [h.overlay _ _ (by decide),preload,(Back.restore (restore j v)).1,
    show j-114+↑(81:Nat)=j-33 by omega]

end Rule30.Quick.Seven.Library.Steer.Switch
