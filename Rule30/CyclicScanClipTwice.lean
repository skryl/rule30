import Rule30.CyclicScanClipPending

/-! The first two generated payloads of any pass can be replaced independently. All intervening displays are unchanged. Both chosen payloads return in order and determine every later unedited pass. -/
namespace Rule30.CyclicScan.Clip
open ForwardLoom.Braid
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Packet (Has evolve agree)
open Plan.Packed (join pack pack_lt pack_bit)
set_option Elab.async false

variable {x y : Row} {m : Nat} {z : Bits}

theorem At.initial (h : At x m 0 z) :
    read x=letter z.1 ∧ run x 10 0=(!z.1) ∧ showWord x=letter (!z.1) ∧
    read (visit x 1)=letter z.2 ∧ run (visit x 1) 10 0=(!z.2) ∧
    showWord (visit x 1)=letter (!z.2) := by
  obtain ⟨a,b,c⟩ := h.leading (by decide)
  have g := h.next
  rw [Clip.leading (by decide)] at g
  obtain ⟨d,e,f⟩ := g.leading (by decide)
  exact ⟨a,c,b,d,f,e⟩

theorem idleHeld (h : At x m 2 z) {j : Nat} (l : j<m) :
    seen x j=idle ∧ sent x j=idle := by
  have g := (h.held (Nat.le_of_lt l)).pins
  rw [later l] at g
  exact g

theorem twice (h : At x m 0 z) (u : Bits) :
    let w := resume x u.1
    let y := pair x u
    let r := rewind m x u
    read x=letter z.1 ∧ showWord x=letter (!z.1) ∧ run x 10 0=(!z.1) ∧
    read w=letter z.2 ∧ showWord w=letter (!z.2) ∧ run w 10 0=(!z.2) ∧
    (∀j,j<m → seen y j=idle ∧ sent y j=idle) ∧
    At r m 0 u ∧ read r=letter u.1 ∧ read (visit r 1)=letter u.2 ∧
    showWord r=letter (!u.1) ∧ showWord (visit r 1)=letter (!u.2) := by
  obtain ⟨a,b,c⟩ := h.leading (by decide)
  obtain ⟨d,e,f⟩ := (h.set (leading (by decide) _) u.1).leading (by decide)
  obtain ⟨g,_,k,i,_,j⟩ := (h.lap u).initial
  exact ⟨a,b,c,d,e,f,fun _ l => idleHeld (h.pending u) l,h.lap u,g,i,k,j⟩

theorem again (h : At x m 0 z) (n : Nat) :
    At (visit x (span m*n)) m 0 (turns z n) := by
  induction n with
  | zero => rw [Nat.mul_zero];exact h
  | succ n ih =>
    have g := ih.lap (invert (turns z n))
    rw [ih.normal] at g
    rw [Nat.mul_succ,visitAdd,turns]
    exact g

theorem recurring (m : Nat) (z : Bits) (e : Row) (n : Nat) :
    At (visit (seed m z e) (span m*n)) m 0 (turns z n) :=
  again (x:=seed m z e) (z:=z) (Shuttle.launch _ _ _) n

theorem diagnostic (m : Nat) (z u : Bits) (e : Row) (n : Nat) :
    let x := visit (seed m z e) (span m*n)
    let y := rewind m x u
    read y=letter u.1 ∧ read (visit y 1)=letter u.2 ∧
    ∀k,At (visit y (span m*k)) m 0 (turns u k) := by
  have a := (recurring m z e n).lap u
  exact ⟨a.initial.1,a.initial.2.2.2.1,again a⟩

end Rule30.CyclicScan.Clip
