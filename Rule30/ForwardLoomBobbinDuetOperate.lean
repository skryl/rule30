import Rule30.ForwardLoomBobbinDuetGate

/-! Arithmetic on the last register. Both controllers come back with
the prescribed successor instructions. Their contents depend on the
actual test result, while their installation is independent of the
two initial values. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Duet
open Action (act below rep)
open Scale (Front lead pass size)

def up : Tape := [3,4,4,4,4,4,4,4,3,4,3,4,4,4,2,3,0,2,2,2,4,2,3,4,4,4,4,4,4,4,4,4,4,4,1,1,4]
def down : Tape := [1,2,2,4,1,1,4,4,1,3,4,4,4,4,4,4,4,4,3,3,1,4]
def inc (c : Control) := expand (hold 4 up c)
def restore (c : Control) : Control := ⟨c.left,c.right++units 2⟩
def wait (c : Control) := hold 4 (List.replicate 21 4) (restore c)
def fall (c : Control) := hold 3 [2] (wait c)
def dec (c d : Control) := expand (hold 4 lead (choose (hold 0 down c) (fall d)))

theorem oneUp : act [4] up=up ∧ below [4] up=units 5 := by
  apply pass.sound
  decide +kernel

theorem oneDown : act Scale.ring down=down ∧ below Scale.ring down=[1] := by
  apply pass.sound
  decide +kernel

theorem larger (c : Control) (m n : Nat) :
    turns (lineUp (inc c) m n) 39=lineUp c m (5*n) := by
  have h := Scale.copies oneUp n
  rw [inc,show 39=2+up.length by rfl,turns.add,first,Scale.start,Scale.unary,
    (routed ..).run h.1,h.2]
  rw [lineUp,units,←Action.rep.mul]
  rfl

theorem smaller (c d : Control) (m n : Nat) :
    turns (lineUp (dec c d) m (5*n)) 38=lineUp c m n := by
  have h := Scale.copies oneDown n
  rw [dec,show 38=2+9+5+down.length by rfl,turns.add,turns.add,turns.add,first,
    (routed ..).large,yes,(routed ..).run h.1,h.2]
  rfl

theorem recovery (c : Control) (m : Nat) :
    turns ⟨3,slot (fall c) m++[3,3]⟩ 1=⟨4,slot (wait c) m⟩ := by
  have h := routed 3 [2] (wait c) m
  have f : 3::act [3,3] [2]=Scale.arrival 3 [2]++[4] := rfl
  have z := Scale.joined h.first f
  rw [h.last,show below [3,3] [2]=[] by rfl,List.append_nil] at z
  exact z

theorem restored (c : Control) (m : Nat) :
    turns ⟨3,slot (fall c) m++[3,3]⟩ 22=lineUp c m 2 := by
  have h := (routed 4 (List.replicate 21 4) (restore c) m).run (Action.none _)
  rw [List.length_replicate,List.append_nil,show below [] (List.replicate 21 4)=[] by rfl,
    List.append_nil] at h
  rw [show 22=1+21 by rfl,turns.add,recovery,wait,h,lineUp,slot,slot,restore,
    List.append_assoc]
  simp only [List.append_assoc]
  rfl

theorem bottom (c d : Control) (m : Nat) :
    turns (lineUp (dec c d) m 2) 38=lineUp d m 2 := by
  rw [dec,show 38=2+9+5+22 by rfl,turns.add,turns.add,turns.add,first,
    (routed ..).small,no,restored]

theorem increment (c : Control) (x y : Nat) :
    turns (loadPair (inc c) x y) 39=loadPair c x (y+1) := by
  rw [loadPair,larger,loadPair,Scale.size.succ]

theorem decrement (c d : Control) (x y : Nat) :
    turns (loadPair (dec c d) x (y+1)) 38=loadPair c x y := by
  rw [loadPair,Scale.size.succ,smaller,loadPair]

theorem zero (c d : Control) (x : Nat) :
    turns (loadPair (dec c d) x 0) 38=loadPair d x 0 :=
  bottom _ _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Duet
