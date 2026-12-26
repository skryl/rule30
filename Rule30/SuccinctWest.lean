import Rule30.SuccinctStrip
import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLoopSize

/-! Any fixed WestEight controller accepts a compact eastern word.
The controller's period, initial western patch and phase are fixed
before any data are chosen. The packed natural is used to state the
semantics. It is unnecessary when reading individual initial cells. -/
namespace Rule30.Succinct
open Plan.Packed
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated
open WestEight.Command
set_option Elab.async false
set_option maxHeartbeats 1700000

namespace Word

def packed (w : Word) := pack w.bit w.width

theorem packed_bit (w : Word) (i : Nat) : w.packed.testBit i=w.bit i := by
  rw [packed,pack_bit]
  by_cases h : i<w.width
  · simp [h]
  rw [w.outside i (by omega),Bool.and_false]

/-- The sentinel distinguishes words with different amounts of
zero padding on the right, including the empty word. -/
def marked (w : Word) := join w (lit [true])

theorem marked_width (w : Word) : Loop.Width w.marked.packed (w.width+1) := by
  constructor
  · intro i l
    rw [packed_bit,outside]
    exact l
  intro _
  rw [packed_bit,Nat.add_sub_cancel,marked,bit,lookup,if_neg (by omega),Nat.sub_self]
  rfl

theorem marked_content (w : Word) (i : Nat) (h : i<w.width) :
    w.marked.packed.testBit i=w.bit i := by
  rw [packed_bit,marked,bit,lookup,if_pos h]
  rfl

theorem marked_injective {u v : Word} (h : u.marked.packed=v.marked.packed) :
    u.expand=v.expand := by
  have le {a b : Word} (g : a.marked.packed=b.marked.packed) : a.width≤b.width := by
    by_cases e : a.width≤b.width
    · exact e
    have t := a.marked_width.2 (by omega)
    rw [g,b.marked_width.1 _ (by omega)] at t
    contradiction
  have z := Nat.le_antisymm (le h) (le h.symm)
  apply List.ext_getElem
  · rw [length,length,z]
  intro i l r
  rw [length] at l r
  have e := congrArg (fun m => Nat.testBit m i) h
  simp only [marked_content u i l,marked_content v i r,in_range u i l,in_range v i r] at e
  exact e

end Word

namespace West
variable {n : Nat} (a : Loop.Control n) (q : Fin n)

def system (w : Word) := between (Loop.tape a q) w

theorem boot (w : Word) :
    system a q w=Loop.boot a q w.packed := by
  funext i
  rw [system,between,Loop.boot,Loop.launch,WestEight.seed,Word.packed_bit]
  split <;> simp_all

theorem common :
    ∃b : Tail (Loop.tape a q), b.lead+b.period≤2^(16*n)+1 ∧
    ∀w : Word,b.machine.explicit.row w.code=system a q w := by
  obtain ⟨s,p,h,l,g⟩ := Loop.periodic a
  refine ⟨⟨s,p,h,g q⟩,l,?_⟩
  intro w
  rw [←Loader.equal,Tail.exact]
  rfl

theorem turns (w : Word) (t : Nat) :
    let x := Rule30.run (system a q w) (8*t)
    Loop.At a (Loop.phase a q t) x (0-↑t) ∧
      East x (0-↑t) (compute (Loop.trace a q t) w.packed) := by
  rw [boot]
  exact Loop.invariant a q w.packed t

theorem growth (w : Word) (t : Nat) :
    Loop.Width (compute (Loop.trace a q t) w.marked.packed) (w.width+1+9*t) :=
  Loop.width a q w.marked_width t

theorem retained {u v : Word} (t : Nat)
    (h : ∀i : Nat,Rule30.run (system a q u.marked) (8*t) (0-↑t+↑i)=
       Rule30.run (system a q v.marked) (8*t) (0-↑t+↑i)) : u.expand=v.expand := by
  simp only [boot] at h
  exact Word.marked_injective (Loop.recover a q a q _ _ t h).2

end West
end Rule30.Succinct
