import Rule30.HiddenFollowRotorBoard
import Rule30.HiddenFollowPathStation

/-!
An intrinsic 17-cell alarm for the register. The reference motion
keeps the station silent forever. All seven other settings cause the
first marker at the same site and time. Its first cell is a second
output, the implication from B to A.
-/
namespace Rule30.HiddenFollow.Phase.Rotor
open HiddenTile
open Ruler (frame)
open Grid.Revisit.PhaseCounter.Delay.Scan (Mark)
open Tally (mark)

def track (n : Nat) := List.replicate (5+2*n) true

theorem length (n : Nat) : distance (List.replicate n true)=1194*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,distance,ih,show span true=1194 by rfl]
    omega

theorem cost (m : Mem) (n : Nat) :
    m.delay+elapsed m.state (track n)+mark (finish m.state (track n))=6081+1776*n ∧
    Tap.value (finish m.state (track n))=m.payload := by
  induction n with
  | zero => rcases m with ⟨_|_,_|_,_|_⟩ <;> decide
  | succ n ih =>
    have s : track (n+1)=true::true::track n := by
      rw [track,show 5+2*(n+1)=5+2*n+1+1 by omega,List.replicate_succ,List.replicate_succ,track]
    have p : (m.state.next true).next true=m.state ∧
        m.state.cost true+(m.state.next true).cost true=1776 := by
      rcases m with ⟨_|_,_|_,_|_⟩ <;> decide
    rw [s,elapsed,elapsed,finish,finish,p.1,←Nat.add_assoc _ _ (elapsed _ _),p.2]
    exact ⟨by omega,ih.2⟩

variable {x : Row} {j i : Int} {m : Mem}

theorem Board.report (h : Board x j m) (a : m≠rest) (n : Nat) :
    Path.Report x (j-1758-612*↑n) (6081+1776*n) m.payload := by
  have z := pulse h.1 h.2.1.start h.2.2 a
  have v : Cold x (j-1194) 50 (track n++[true]) := by
    rw [track,←List.replicate_succ']
    exact h.2.2.tail _
  rw [←(cost m n).2]
  exact Path.station z v (cost m n).1 (by rw [track,length];omega) (by omega)

theorem Board.dark (h : Board x j rest) (l : i+16<j) (t : Nat) (d : Bool) :
    ¬Mark (run x t) i d := by
  let n := (j-i).toNat+t
  have r := (h.clock t).2 n
  intro g
  refine Path.dark (i:=i-↑t) r (by omega) (by rw [length];unfold n;omega) d ?_
  intro k b
  rw [frame,show i-↑t+↑k+↑t=i+↑k by omega]
  exact g k b

/-- The detector uses no date input, moving index, or read of the rotor itself. -/
theorem alarm (m : Mem) :
    (∃t d,Mark (run (load m) t) (-1758) d) ↔ m≠rest := by
  constructor
  · rintro ⟨t,d,w⟩ rfl
    exact (prepared rest).dark (i:=-1758) (by decide) t d w
  intro a
  exact ⟨6081,m.payload,((prepared m).report a 0).2.1 _ |>.mpr rfl⟩

theorem normal (m : Mem) (a : m≠rest) :
    Path.Report (load m) (-1758) 6081 m.payload := (prepared m).report a 0

private theorem shift {v : List Bool} {p t : Nat} (c : Cold (frame x t) j p v) :
    Cold (run x t) (j+↑t) p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons b v ih =>
    rw [Cold] at c ⊢
    rw [show j+↑t-↑(span b)=j-↑(span b)+↑t by omega]
    refine ⟨?_,ih c.2⟩
    intro k l
    rw [←c.1 k l,frame,show j-↑(span b)+↑t+↑k=j-↑(span b)+↑k+↑t by omega]

theorem physical {t : Nat} (h : Board (frame x t) j m) :
    Board (run x t) (j+↑t) m := by
  refine ⟨?_,?_,fun n => shift (h.2.2 n)⟩
  · intro k l
    rw [←h.1 k l,frame,show j+↑t+↑k=j+↑k+↑t by omega]
  intro q k l
  rw [←h.2.1 q k l,frame,
    show j+↑t+837+1194*↑q+↑k=j+837+1194*↑q+↑k+↑t by omega]

/-- Diagnostic assignment at an arbitrarily late aligned contact. The same
physical station also catches these launches, after a flight of variable length.
An external edit is used only in this theorem, never in 'alarm' or 'normal'. -/
theorem intervene (m : Mem) (a : m≠rest) (n : Nat) :
    let t := 612*n
    let y := write (run (load rest) t) t m
    (∀u,u<t → ∀d,¬Mark (run (load rest) u) (-1758) d) ∧
    (∀k,Cycle (frame y (34*k)) t m) ∧
    Path.Report y (-1758) (6081+1776*n) m.payload := by
  have h := (prepared rest).returning (18*n)
  rw [show 34*(18*n)=612*n by omega] at h
  have u := physical h
  rw [Int.zero_add] at u
  have w := u.write m
  refine ⟨fun r _ d => (prepared rest).dark (i:=-1758) (by decide) r d,w.stream,?_⟩
  have z := w.report a n
  rwa [show (↑(612*n:Nat):Int)-1758-612*↑n= -1758 by omega] at z

end Rule30.HiddenFollow.Phase.Rotor
