import Rule30.BobbinLogicTailSwitchProgram
import Rule30.BobbinLogicEnergyResult

/-! Run a single ordinary binary Bobbin tape. Each checkpoint records
both the continuing controller and the new raw selector highs. The
checkpoint time is a sweep count, not a physical alarm. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 18000

def load (u : List Op) (b : Bool) (w : Data) :=
  Energy.literal 4 (machine (compile u) b w).ones

theorem raw (u v : List Op) (b : Bool) (w : Data) :
    let x := load (u++v) b w
    read x (stamp x (22*u.length)) =
      machine (compile v) (execute u b w).1 (execute u b w).2 := by
  dsimp only [load]
  rw [Fifo.exact,Energy.install]
  exact checkpoint u v b w

theorem active (u v : List Op) (b : Bool) (w : Data) :
    let x := load (u++v) b w
    stamp x (22*u.length) < stamp x (22*u.length+1) := by
  have g := raw u v b w
  dsimp only at g ⊢
  rw [stamp]
  apply Nat.lt_add_of_pos_right
  apply List.length_pos_iff.mpr
  intro e
  rw [read,e,scan] at g
  have a := congrArg State.ones g
  cases h : (execute u b w).1 <;> simp [machine,core,h,symbol] at a

theorem compare (c : Code) (w : Data) :
    ∃p q : Tape, (machine c false w).ones = [4]++p++[2]++q ∧
      (machine c true w).ones = [2]++p++[4]++q := by
  exact ⟨c.prefixWord++encode w++c.suffixWord,c.clock,by
    simp [machine,core,symbol,List.append_assoc]⟩

private theorem last (w : Data) (h : w≠[]) : ∃u b, w=u++[b] := by
  induction w with
  | nil => exact False.elim (h rfl)
  | cons b w ih =>
    by_cases z : w=[]
    · exact ⟨[],b,by rw [z];rfl⟩
    obtain ⟨v,d,e⟩ := ih z
    exact ⟨b::v,d,by rw [e];rfl⟩

/-- Switching just the two rails changes the storage result on
every nonempty input. In fact its last high alone distinguishes them. -/
theorem different (w : Data) (h : w≠[]) :
    (encode (transform false w)).reverse.head? ≠
      (encode (transform true w)).reverse.head? := by
  obtain ⟨u,b,rfl⟩ := last w h
  cases b <;> simp [encode,transform,List.flatMap_append,change,symbol]

theorem feedback (u v : List Op) (f : Op) (b : Bool) (w : Data) :
    let x := load (u++f::v) b w
    let p := execute u b w
    read x (stamp x (22*u.length)) = machine (assemble f (compile v)) p.1 p.2 ∧
    read x (stamp x (22*u.length+22)) = machine (compile v) (f p.1) (transform p.1 p.2) := by
  dsimp only
  constructor
  · exact raw u (f::v) b w
  have h := raw u (f::v) b w
  dsimp only at h
  rw [Fifo.exact] at h
  rw [Fifo.exact,turns.add,h,compile,advance]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch
