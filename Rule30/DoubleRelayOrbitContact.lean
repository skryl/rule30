import Rule30.DoubleRelayOrbitWave

/-!
When a zero-test pulse reaches a fresh pair A,B, it acts on both cells.
The two possible alignments require two or three ticks. In either case
an edit of just the control cell toggles the write on A.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit
open Packet Plan.Packed Ruler

def cells (d : Bool) := 4+d.toNat
def delay (d : Bool) := if d then 2 else 3
def label (d : Bool) (q : Bool) := if d then packLead q else marker q
def port (d : Bool) : Int := 3+d.toNat
def Gate (x : Row) (d q : Bool) := Has x 1 (cells d) (label d q)
def A (x : Row) := x 0
def B (x : Row) := x (-1)
def output (x : Row) (d : Bool) := frame x (delay d)
def flip (x : Row) (d : Bool) := Recurrent.toggle x (port d)
def receive (x : Row) (d q : Bool) := B x ^^ (if d then A x else A x ^^ q)

variable {x : Row} {d q : Bool}

theorem Gate.input (h : Gate x d q) : x (port d)=q := by
  have g := (h (2+d.toNat) (by unfold cells;omega)).symm
  rw [show (1:Int)+↑(2+d.toNat)=port d by unfold port;omega] at g
  exact g.trans (by cases d <;> cases q <;> rfl)

theorem Gate.flipped (h : Gate x d q) : Gate (Orbit.flip x d) d (!q) := by
  have g := Recurrent.changed (show Has x 1 (cells d) (label d q) from h) (2+d.toNat)
  rw [show (1:Int)+↑(2+d.toNat)=port d by unfold port;omega,
    show label d q ^^^ (1 <<< (2+d.toNat))=label d (!q) by cases d <;> cases q <;> rfl] at g
  exact g

private theorem table (d q a b : Bool) (v : Fin 4) :
    let w := join 1 2 (b.toNat+2*a.toNat) (join 1 (cells d) (label d q) v.val)
    (evolve w (delay d)).testBit 1=(a ^^ q) ∧
      (evolve w (delay d)).testBit 0=(b ^^ (if d then a else a ^^ q)) := by
  decide +revert +kernel

theorem Gate.act (h : Gate x d q) :
    A (output x d)=(A x ^^ q) ∧ B (output x d)=receive x d q := by
  have t : Has x (-1) 2 ((B x).toNat+2*(A x).toNat) := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
    · change _=B x
      cases A x <;> cases B x <;> rfl
    change _=A x
    cases A x <;> cases B x <;> rfl
  let v : Fin 4 := ⟨pack (fun i => x (1+↑(cells d)+i)) 2,pack_lt _ _⟩
  have more : Has x (1+cells d) 2 v.val := by intro i hi;simp [v,pack_bit,hi]
  have s := (t.append (Has.append h more)).after (m:=2) (delay d) (by cases d <;> decide)
  have g := (s 1 (by decide)).symm.trans (table d q (A x) (B x) v).1
  have u := (s 0 (by decide)).symm.trans (table d q (A x) (B x) v).2
  rw [show (-1:Int)+↑(delay d)+↑(1:Nat)=0+↑(delay d) by omega] at g
  rw [show (-1:Int)+↑(delay d)+↑(0:Nat)= -1+↑(delay d) by omega] at u
  exact ⟨g,u⟩

theorem Gate.divert (h : Gate x d q) :
    A (output (flip x d) d)=(!A (output x d)) ∧
    B (output (flip x d) d)=(B (output x d) ^^ !d) := by
  obtain ⟨r,s⟩ := h.act
  obtain ⟨f,g⟩ := h.flipped.act
  have a : A (flip x d)=A x := by
    rw [A,flip,Recurrent.toggle,if_neg (by unfold port;omega)];rfl
  have b : B (flip x d)=B x := by
    rw [B,flip,Recurrent.toggle,if_neg (by unfold port;omega)];rfl
  unfold receive at g s
  rw [a] at f
  rw [a,b] at g
  rw [f,g,r,s]
  cases d <;> cases q <;> cases A x <;> cases B x <;> decide

end Rule30.Two.SignedRelay.Restore.Orbit
