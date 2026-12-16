import Rule30.CyclicScanClipVisits

/-! Both active writes are independently assignable before any idle blocks. The two written payloads then survive every idle visit, and the complete western installation returns to its original form. -/
namespace Rule30.CyclicScan.Clip
open ForwardLoom.Braid
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Packet (Has evolve agree)
open Plan.Packed (join pack pack_lt pack_bit)
set_option Elab.async false

def pair (x : Row) (u : Bits) := resume (resume x u.1) u.2
def rewind (m : Nat) (x : Row) (u : Bits) := visit (pair x u) m

variable {x : Row} {z : Bits} {m j : Nat}

theorem leading (l : j<2) (m : Nat) : active m j=true := by
  rw [active,Nat.mod_eq_of_lt (by unfold span;omega)]
  exact decide_eq_true l

theorem later (l : j<m) : active m (j+2)=false := by
  rw [active,Nat.mod_eq_of_lt (by unfold span;omega)]
  simp

theorem At.leading (h : At x m j z) (l : j<2) :
    read x=letter z.1 ∧ showWord x=letter (!z.1) ∧ run x 10 0=(!z.1) := by
  have q := h.pins
  have g := h.prepared
  rw [Clip.leading l] at g q
  exact ⟨q.1,q.2,site (z:=z)
    (y:=tail true (Shuttle.stock (feed m) (j+1))) g⟩

theorem At.agrees (h : At x m j z) (l : j<2) : resume x (!z.1)=run x period := by
  have g := h.prepared
  rw [Clip.leading l] at g
  rw [resume,unaltered (z:=z) (y:=tail true (Shuttle.stock (feed m) (j+1))) g,←run_add]
  rfl

theorem At.pending (h : At x m 0 z) (u : Bits) : At (pair x u) m 2 u :=
  (h.set (Clip.leading (by decide) _) u.1).set (Clip.leading (by decide) _) u.2

theorem At.held (h : At x m 2 z) (l : j≤m) : At (visit x j) m (j+2) z := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have a := (ih (by omega)).next
    rw [later (by omega),rotate,if_neg (by decide)] at a
    rw [visitAdd]
    exact a

theorem At.lap (h : At x m 0 z) (u : Bits) : At (rewind m x u) m 0 u := by
  have g := (h.pending u).held (Nat.le_refl m)
  have a := (periodic m).same
  rw [Nat.zero_add] at a
  change Shuttle.stock (feed m) (m+2)=_ at a
  rw [At,Shuttle.Live,a] at g
  exact g

theorem At.normal (h : At x m 0 z) : rewind m x (invert z)=visit x (span m) := by
  have q := h.set (Clip.leading (by decide) _) (!z.1)
  rw [rewind,pair,invert,q.agrees (by decide),h.agrees (by decide),span,
    show m+2=1+1+m by omega,visitAdd,visitAdd]
  rfl

end Rule30.CyclicScan.Clip
