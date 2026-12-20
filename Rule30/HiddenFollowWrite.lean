import Rule30.HiddenFollowRecurrence
import Rule30.HiddenSparkMemory

/-!
The local equation holds for all independent settings of both
operands, the address and the old target, on arbitrary rows outside
the cone. In the actual row, the two signed entries differ, so the
address determines whether the target changes.
-/
namespace Rule30.HiddenFollow.Running
open HiddenTile HiddenTile.Relay
open Ruler (frame)

variable {x y : Row} {j : Int} {u : Nat} {g : Gate}

def Gate.left (g : Gate) (x : Row) (j : Int) := x (j+1+↑g.u) ^^ g.s
def Gate.right (g : Gate) (x : Row) (j : Int) := x (j+1+↑g.v) ^^ g.t
def Gate.pick (g : Gate) (x : Row) (j : Int) := select (x j) (g.left x j) (g.right x j)

def Gate.Guards (g : Gate) (x y : Row) (j : Int) :=
  ∀ i : Nat, i<17 → i≠g.u → i≠g.v → y (j+1+↑i)=x (j+1+↑i)

theorem Gate.Live.bounds (h : g.Live x j) :
    3≤g.delay ∧ g.delay≤9 ∧ g.u<17 ∧ g.v<17 ∧ g.u≠g.v := by
  obtain ⟨_,_,_,l,r,_,a,b,c,w,_⟩ := h
  exact ⟨l,r,Nat.lt_of_lt_of_le a w,Nat.lt_of_lt_of_le b w,c⟩

theorem Gate.Live.distinct (h : g.Live x j) :
    g.left x j≠g.right x j := by
  obtain ⟨_,_,q,_,_,_,a,b,_,_,e,_⟩ := h
  rw [left,right,q g.u a,q g.v b]
  exact e

private theorem low (x : Row) (j : Int) :
    Strip x (j+1-↑(2:Nat)) 2 (2*(x j).toNat+(x (j-1)).toNat) := by
  intro i e
  rcases show i=0 ∨ i=1 by omega with a|a
  · rw [a,show j+1-↑(2:Nat)+↑(0:Nat)=j-1 by omega]
    cases x j <;> cases x (j-1) <;> rfl
  rw [a,show j+1-↑(2:Nat)+↑(1:Nat)=j by omega]
  cases x j <;> cases x (j-1) <;> rfl

theorem Gate.Live.universal (h : g.Live x j) (r : g.Guards x y j) :
    frame y g.delay (j-1)=(y (j-1) ^^ g.pick y j) := by
  obtain ⟨n,w,q,_,_,l,_,_,_,k,_,law⟩ := h
  let b := y (j+1+↑g.u)
  let c := y (j+1+↑g.v)
  have z : Strip y (j+1) n (g.inputs w b c) := by
    intro i hi
    rw [inputs,Cascade.change_bit,Cascade.change_bit]
    by_cases e : i=g.v
    · rw [if_pos e,e]
    rw [if_neg e]
    by_cases f : i=g.u
    · rw [if_pos f,f]
    rw [if_neg f,r i (by omega) f e,q i hi]
  have lt : 2*(y j).toNat+(y (j-1)).toNat<2^2 := by
    have := Bool.toNat_lt (y j)
    have := Bool.toNat_lt (y (j-1))
    omega
  have p := evolve (Pace.join (low y j) z lt) g.delay
  have q := p 0 (by omega)
  rw [show j+1-↑(2:Nat)+↑(0:Nat)=j-1 by omega] at q
  exact q.trans (law _ _ b c)

theorem Gate.Live.write (h : g.Live x j) :
    frame x g.delay (j-1)=(x (j-1) ^^ g.pick x j) :=
  h.universal (fun _ _ _ _ => rfl)

theorem Gate.Live.copy (h : g.Live x j) (e : ∀ i, j<i → y i=x i) : g.Live y j := by
  obtain ⟨n,w,q,z⟩ := h
  refine ⟨n,w,?_,z⟩
  intro i l
  rw [e _ (by omega),q i l]

theorem Gate.Live.switch (h : g.Live x j) (e : Rightmost y x j) :
    g.pick y j=(!g.pick x j) := by
  have a := h.distinct
  rw [pick,pick,show g.left y j=g.left x j by rw [left,left,e.2 _ (by omega)],
    show g.right y j=g.right x j by rw [right,right,e.2 _ (by omega)]]
  exact (show ∀ a b c d : Bool, a≠b → c≠d → select a c d=(!select b c d) by decide)
    _ _ _ _ e.1 a

theorem Gate.Live.difference (h : g.Live x j) (e : Rightmost y x j) :
    (frame y g.delay (j-1)≠y (j-1)) ↔ frame x g.delay (j-1)=x (j-1) := by
  rw [h.write,(h.copy e.2).write,h.switch e]
  exact (show ∀ a b c : Bool, ((a ^^ !c)≠a ↔ (b ^^ c)=b) by decide) _ _ _

end Rule30.HiddenFollow.Running
