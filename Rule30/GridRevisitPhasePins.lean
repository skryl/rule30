import Rule30.GridRevisitPhaseDecision

/-!
The live state and the next instruction are simultaneous raw
cells 879 places apart. At the last read a third raw cell gates
the all-time alarm. A separate check distinguishes data present
at a cell from the proved causal role of the live state cell.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fold
open HiddenFollow.Phase
open HiddenTile.Register (detector)

variable {x : Row} {j : Int} {p : Nat} {z : Bool} {v : List Bool}

theorem pin (h : Cold x j p (z::v)) : x (j-360)=(z ^^ bias p) := by
  rw [Cold] at h
  have w : 360≤span z ∧ span z+span (!z)=2031 := by cases z <;> decide
  have g := h.1 (span z-360) (by omega)
  rw [show j-↑(span z)+↑(span z-360:Nat)=j-360 by omega] at g
  have y := bit z p
  rw [slot,Nat.testBit_two_pow_mul_add _ (parts (!z) (p+13)).1,if_neg (by omega),
      show 1671-span (!z)=span z-360 by omega] at y
  exact g.trans y

variable (a b c f : Bool) (u v : List Bool) (r : Bool)

theorem stored :
    row a b c f (u++r::v) (port (u++r::v).length-1194-↑(width u)-360)=
      ((!r) ^^ bias (16+26*u.length)) := by
  have h := (loaded a b c f (u++r::v)).2
  rw [program,code_append,List.append_assoc,Cold] at h
  have z := h.2.skip
  rw [code,List.cons_append,show (span true:Int)=1194 by rfl,
    (lengths u).1,show 3+13+13*(2*u.length)=16+26*u.length by omega] at z
  exact pin z

theorem operand :
    run (row a b c f (u++r::v)) (stamp u) (tap u (r::v)-879)=r := by
  have h := (entered a b c f u (r::v)).2
  rw [code,List.cons_append] at h
  have z := pin h
  rw [show bias 531=true by decide,Bool.xor_true,Bool.not_not] at z
  rw [tap,show edge u (r::v)+519-879=edge u (r::v)-360 by omega]
  exact z

theorem raw :
    let x := row a b c f (u++r::v)
    let i := tap u (r::v)
    run x (stamp (u++[r])) (tap (u++[r]) v)=
      (run x (stamp u) i || run x (stamp u) (i-879)) := by
  dsimp only
  rw [operand,update]

theorem last :
    run (row a b c f u) (stamp u) (tap u []-2073)=f := by
  have h := (entered a b c f u []).2
  rw [List.append_nil,code,List.nil_append,suffix,gate,Bridge.head,List.cons_append,
    List.cons_append,Cold] at h
  have z := pin h.2
  rw [show bias (531+13)=true by decide,Bool.xor_true,Bool.not_not,
      show (span true:Int)=1194 by rfl] at z
  rw [tap,show edge u []+519-2073=edge u []-1194-360 by omega]
  exact z

theorem terminal :
    let x := row a b c f u
    let t := stamp u
    let i := tap u []
    detector.eventually x ↔ (run x t i || !run x t (i-2073))=true := by
  have z := report a b c f u []
  rw [List.append_nil] at z
  dsimp only
  rw [signal,z,last]
  rfl

end Rule30.Grid.Revisit.PhaseCounter.Fold
