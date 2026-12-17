import Rule30.GridWireAlarm

/-!
Three physical register cells pass through two successive Peres
gates. Each of the eight possible values at the intermediate register
has its own distinct image in the second gate. The original input is
restored later on the same orbit and the whole sequence repeats.
-/
namespace Rule30.Grid.Wire.Peres
open Register (above read Four)
open Beat (load clock)

structure Ready (x : Row) (i : Int) (t : Nat) (p : Data) : Prop where
  upper : above x i t
  phase : (i-↑t)%7=2
  cells : read x i=raw p

theorem move {x : Row} {i : Int} {t : Nat} {p q : Data} (h : Ready x i t p) (n u : Nat)
    (a : (t+n)%4=u%4) (b : (t+n)%7=u%7) (g : Register.drive (raw p) t n=raw q) :
    Ready (run x n) (i+↑n) u q := by
  refine ⟨?_,by have := h.phase;omega,?_⟩
  · intro j l
    rw [Register.kept h.upper n j l,clock,clock,a]
  rw [Register.transfer h.upper h.phase,h.cells,g]

theorem first_gate {x : Row} {i : Int} {p : Data} (h : Ready x i 52 p) :
    Ready (run x 69) (i+69) 9 (gate p) :=
  move h 69 9 (by decide) (by decide) (sequences p).1

theorem second_gate {x : Row} {i : Int} {p : Data} (h : Ready x i 9 p) :
    Ready (run x 47) (i+47) 56 (gate p) :=
  move h 47 56 (by decide) (by decide) (sequences p).2.1

theorem restore {x : Row} {i : Int} {p : Data} (h : Ready x i 56 (gate (gate p))) :
    Ready (run x 108) (i+108) 52 p :=
  move h 108 52 (by decide) (by decide) (sequences p).2.2

theorem returns {x : Row} {i : Int} {p : Data} (h : Ready x i 52 p) :
    Ready (run x 224) (i+224) 52 p := by
  have q := restore (second_gate (first_gate h))
  rw [←run_add,←run_add,show i+69+47+108=i+224 by omega] at q
  exact q

theorem recurrent {x : Row} {i : Int} {p : Data} (h : Ready x i 52 p) (m : Nat) :
    Ready (run x (224*m)) (i+↑(224*m:Nat)) 52 p := by
  induction m with
  | zero => simpa [run] using h
  | succ m ih =>
    rw [Nat.mul_succ,run_add,Int.natCast_add,←Int.add_assoc]
    exact returns ih

theorem installed {w : Digits} {m : Nat} {p : Data} (h : Packet w m p) :
    Ready (run (load w) 52) (-↑(index m)+52) 52 p := by
  refine ⟨?_,by unfold index;omega,restored h 0⟩
  exact (Beat.front h.first 52).2

theorem delivered {w : Digits} {m : Nat} {p : Data} (h : Packet w m p) :
    Ready (run (load w) (112*m+9)) 4 9 (gate p) := by
  refine ⟨?_,by decide,(crossing h).2.2.2⟩
  intro i l
  rw [(Beat.front h.first _).2 _ (by unfold index;omega),clock,clock,
    show (112*m+9)%4=9%4 by omega]

theorem coupled {w : Digits} {m : Nat} {p : Data} (h : Packet w m p) :
    read (run (load w) (index m+4)) 4=raw (gate p) ∧
      read (run (load w) (index m+51)) 51=raw (gate (gate p)) := by
  have g := delivered h
  have d := second_gate g
  rw [←run_add] at d
  exact ⟨g.cells,d.cells⟩

def overwrite (x : Row) (i : Int) (q : Data) : Row := fun j =>
  if j=i-1 then q.b else if j=i-2 then q.c else if j=i-3 then q.d else x j

theorem edited {x : Row} {i : Int} {t : Nat} {p : Data} (h : Ready x i t p) (q : Data) :
    Ready (overwrite x i q) i t q := by
  refine ⟨?_,h.phase,?_⟩
  · intro j l
    rw [overwrite,if_neg (by omega),if_neg (by omega),if_neg (by omega),h.upper _ l]
  have a : x i=true := congrArg Four.marker h.cells
  simp (disch := omega) only [overwrite,Register.read,raw,if_neg,if_pos,ite_true,a]

/-- Only the three generated data cells are changed in this test.
All earlier writes, the carrier and the rest of the tape stay fixed. -/
theorem selected {w : Digits} {m : Nat} {p : Data} (h : Packet w m p) (q : Data) :
    let x := run (load w) (index m+4)
    read (run (overwrite x 4 q) 47) 51=raw (gate q) :=
  (second_gate (edited (delivered h) q)).cells

theorem faithful (x y : Data) (h : gate x=gate y) : x=y := by
  rw [←(reversible x).2,←(reversible y).2,h]

end Rule30.Grid.Wire.Peres
