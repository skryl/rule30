import Rule30.MarchTapHold

namespace Rule30.MovingReel.March.Tap
open Sand (Difference)
open Log (Tape Diff)
open Toggle (Plan Ready skip frame edge)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable {x y z : Row} {a b d e : Bool} {u : Duo.Instruction} {i j k n : Nat}
variable {p : Plan} {h g : Tape} {r s : Int}

/-! One literal cell per completed command at any later frame.
The first differing assignment is the first unequal sample. -/
def trace (z : Row) (p : Plan) (n : Nat) (h : Tape) : Tape :=
  fun i=>drive z p h n (address p n i)

theorem code (z : Row) (p : Plan) (w : Diff h g i) (l : i<n) :
    Diff (trace z p n h) (trace z p n g) i := by
  have e := lasting z p w l
  exact ⟨fun _ u=>e.2 _ (prior p _ u),e.1⟩

theorem localBit (z : Row) (p : Plan) (l : i<n) (w : ∀j<i,h j=g j) :
    trace z p n h i=trace z p n g i ↔ h i=g i := by
  constructor
  · intro e
    by_cases v : h i=g i
    · exact v
    exact False.elim ((code z p ⟨w,v⟩ l).2 e)
  intro d
  let x : Tape := fun j=>if j=i then !(h i) else h j
  have u : Diff h x i :=
    ⟨fun j v=>by simp [x,show j≠i by omega],by simp [x]⟩
  have v : Diff g x i := ⟨fun j t=>(w j t).symm.trans (u.1 j t),d ▸ u.2⟩
  exact (by decide : ∀a b c : Bool,a≠c → b≠c → a=b) _ _ _
    (code z p u l).2 (code z p v l).2

theorem identify (z : Row) (p : Plan) (l : k≤n) :
    (∀i<k,trace z p n h i=trace z p n g i) ↔ ∀i<k,h i=g i := by
  constructor
  · intro d
    induction k with
    | zero => intro i g;omega
    | succ k ih =>
      have v := ih (by omega) (fun i e=>d i (by omega))
      intro i e
      exact (localBit z p (show i<n by omega) (h:=h) (g:=g)
        (fun j r=>v j (by omega))).mp (d i e)
  intro d i v
  exact (localBit z p (show i<n by omega) (h:=h) (g:=g)
    (fun j r=>d j (by omega))).mpr (d i v)

theorem physical (z : Row) (p : Plan) (n : Nat) (h : Tape) :
    (∀i<n,frame z p n (address p n i)=trace z p n h i) ↔
    (∀i<n,Toggle.arm p i z=h i) := by
  rw [←natural z p n]
  exact identify z p (h:=raw z p) (g:=h) (Nat.le_refl n)

end Rule30.MovingReel.March.Tap
