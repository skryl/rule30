import Rule30.CyclicScanClipBank

/-! The two writes coexist on one row. They remain available for joint or separate replacement at any idle commitment. The two chosen values then emerge in order behind all the remaining intervening blocks. -/
namespace Rule30.CyclicScan.Clip
open ForwardLoom.Braid
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Packet (Has evolve agree)
open Plan.Packed (join pack pack_lt pack_bit)
set_option Elab.async false

variable {x : Row} {m j : Nat} {z : Bits}

theorem At.waiting (h : At x m (j+2) z) (l : j<m) :
    run x 17 1=(!z.2) ∧ run x 17 (-3)=(!z.1) := by
  have g := h.bankRead
  rw [later l] at g
  exact g

theorem simultaneous (h : At x m 0 z) (u : Bits) :
    let w := resume x u.1
    let r := run (assign w u.2) 7
    r 1=u.1 ∧ r (-3)=u.2 ∧
      ∀j,j<m → run (visit (pair x u) j) 17 1=(!u.2) ∧
        run (visit (pair x u) j) 17 (-3)=(!u.1) := by
  have p := (h.set (leading (by decide) _) u.1).prepared
  rw [leading (by decide)] at p
  have a := socket (z:=(z.2,u.1)) (y:=tail true (Shuttle.stock (feed m) (1+1))) p u.2
  exact ⟨a.2.atCells.1,a.2.atCells.2.1,fun _ l => ((h.pending u).held (Nat.le_of_lt l)).waiting l⟩

theorem stay (h : At x m (j+2) z) {k : Nat} (l : j+k≤m) :
    At (visit x k) m (j+k+2) z := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have g := (ih (by omega)).next
    rw [later (by omega),rotate,if_neg (by decide)] at g
    rw [visitAdd]
    exact g

theorem reassign (h : At x m (j+2) z) (l : j<m) (v : Bits) :
    let u := advance x false v
    let r := visit u (m-j-1)
    (∀i,i<m-j-1 → seen u i=idle ∧ appendAt u i=idle) ∧
    At r m 0 v ∧ read r=letter v.1 ∧ read (visit r 1)=letter v.2 := by
  have g := h.write v
  rw [later l,show j+2+1=j+1+2 by omega] at g
  have a := stay g (k:=m-j-1) (by omega)
  have b := (periodic m).same
  rw [Nat.zero_add] at b
  rw [show j+1+(m-j-1)+2=span m by unfold span;omega,At,Shuttle.Live,b] at a
  change At _ m 0 v at a
  refine ⟨?_,a,a.initial.1,a.initial.2.2.2.1⟩
  intro i hi
  have q := stay g (k:=i) (by omega)
  have p := q.pins
  rw [later (by omega)] at p
  exact ⟨p.1,q.matches.trans p.2⟩

end Rule30.CyclicScan.Clip
