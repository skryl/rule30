import Rule30.TransitPanelBridge

/-!
The higher result is a literal input of the lower command. This
holds on every visit. A separate interval law permits arbitrary
replacement of the shared bit and the entire lower tape at a write.
-/
namespace Rule30.Transit.Panel.Bridge
open Ruler

variable (v : Bridge) (g k : Program) (n : Nat)

def send := v.first+v.up.write g n
def receive := v.second+v.down.load (v.wire g k) (n+1)
def answer := v.second+v.down.write (v.wire g k) (n+1)
def reload := v.second+v.down.load (v.wire g k) (n+2)

theorem order :
    v.send g n<v.receive g k n ∧ v.receive g k n<v.answer g k n ∧
      v.answer g k n<v.reload g k n := by
  have uh := v.high.2.2.2
  have dl := v.low.2.2.2
  have ur := v.up.driven.1
  have dr := v.down.driven.1
  have d := v.down.order (v.wire g k) (n+1)
  rw [show n+1+1=n+2 by omega] at d
  have a := (v.up.schedule g n).2.2.1
  have b := v.down.enough
  unfold send receive answer reload
  refine ⟨?_,by omega,by omega⟩
  rw [Port.write,v.high.2.2.1]
  unfold Packed.finish at a
  unfold Packed.ticks at b
  rw [v.low.2.2.1,Nat.mul_succ] at d
  rw [v.low.2.2.1] at b
  omega

variable {v : Bridge} {y : Row}

theorem Ready.write (h : v.Ready y) :
    frame y (v.send g n) v.j=((g.state (n+1)).act (v.entry y)).d := by
  have z := congrArg Data.d (h.upper.output g n)
  rw [v.high.2.1,← add] at z
  simpa only [send,entry,read,Cells.read,cells,show v.j+3-3=v.j by omega] using z

theorem Ready.input (h : v.Ready y) :
    frame y (v.receive g k n) v.j=(((v.wire g k).state (n+1)).act (v.target y)).a := by
  have z := congrArg Data.a (h.lower.input (v.wire g k) (n+1))
  rw [v.low.2.1,← add] at z
  exact z

theorem Ready.handoff (h : v.Ready y) :
    frame y (v.receive g k n) v.j=frame y (v.send g n) v.j := by
  rw [h.input,h.write,h.shared]

def Result (c : Command) (a : Bool) (u : Data) (w : Row) (j : Int) :=
  (read w j).b=(u.b ^^ c.op.b a) ∧
  (read w j).d=(u.d ^^ c.op.d a u.b)

theorem Ready.operate (h : v.Ready y) :
    let u := read (frame y (v.receive g k n)) v.j
    let w := frame y (v.answer g k n)
    Result (k (n+1)) (frame y (v.send g n) v.j) u w v.j ∧
      read (frame y (v.reload g k n)) v.j=read w v.j := by
  have a := h.lower.computes (v.wire g k) (n+1)
  have b := h.lower.reloads (v.wire g k) (n+1)
  rw [v.low.2.1,← add,← add] at a b
  refine ⟨?_,b⟩
  rw [← h.handoff g k n]
  dsimp only [receive,answer,Result]
  rw [a]
  exact ⟨rfl,rfl⟩

variable (v)

/-- Replace the shared D and any lower bits in a separate copy.
The new D controls both lower gates on the same dates. -/
theorem transfer (m : Matches y (frame v.x (v.send g n)) v.j) :
    let u := frame y (v.receive g k n-v.send g n)
    let w := frame y (v.answer g k n-v.send g n)
    u v.j=y v.j ∧ Result (k (n+1)) (y v.j) (read u v.j) w v.j ∧
      read (frame y (v.reload g k n-v.send g n)) v.j=read w v.j := by
  obtain ⟨l,b,c⟩ := v.order g k n
  let d := v.receive g k n-v.send g n
  let e := v.answer g k n-v.receive g k n
  let f := v.reload g k n-v.answer g k n
  have keep := m.polar d
  rw [← add,Nat.add_sub_of_le (Nat.le_of_lt l),v.ready.handoff] at keep
  have same : frame y d v.j=y v.j :=
    (show ∀ a b c : Bool, (a ^^ c)=(b ^^ c) → a=b by decide) _ _ _ keep
  have u := m.time d
  rw [← add,Nat.add_sub_of_le (Nat.le_of_lt l),receive,add,← v.low.1,← v.low.2.1] at u
  have gate := (v.down.instruction (v.wire g k) (n+1) u).1
  have w := m.time (v.answer g k n-v.send g n)
  rw [← add,Nat.add_sub_of_le (show v.send g n≤v.answer g k n by omega),
    answer,add,← v.low.1,← v.low.2.1] at w
  have back := v.down.keep (v.wire g k) (n+1) w
  have ee : e=v.down.write (v.wire g k) (n+1)-v.down.load (v.wire g k) (n+1) := by
    rw [show e=v.answer g k n-v.receive g k n by rfl,answer,receive,Nat.add_sub_add_left]
  have ff : f=v.down.load (v.wire g k) (n+2)-v.down.write (v.wire g k) (n+1) := by
    rw [show f=v.reload g k n-v.answer g k n by rfl,reload,answer,Nat.add_sub_add_left]
  rw [← v.low.2.1] at same
  refine ⟨by rwa [← v.low.2.1],?_,?_⟩
  · dsimp only [Result]
    rw [show v.answer g k n-v.send g n=d+e by unfold d e;omega,add,ee,
      ← v.low.2.1,gate,← same]
    exact ⟨rfl,rfl⟩
  rw [show v.reload g k n-v.send g n=v.answer g k n-v.send g n+f by unfold f;omega,
    add,ff,← v.low.2.1]
  exact back

end Rule30.Transit.Panel.Bridge
