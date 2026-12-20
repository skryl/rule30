import Rule30.HiddenFollowWrite

/-!
A write followed by an exact reread on the same orbit. The next
read time and gate work for either setting of the written cell,
and for every row west of it. The cell can change during the gap.

An infinite schedule witnesses these local equations. It gives no
physical mechanism for identifying the dates or commanding the gates.
-/
namespace Rule30.HiddenFollow.Running
open HiddenTile HiddenTile.Relay
open Ruler (frame)

variable {x y : Row} {j : Int} {s t : Nat} {g : Gate}

def East (y x : Row) (j : Int) := ∀ i, j<i → y i=x i

theorem East.later (e : East y x j) (t : Nat) : East (frame y t) (frame x t) j :=
  fun i l => Ruler.same (a:=j+1) (fun k v => e k (by omega)) t i (by omega)

theorem East.equal (e : East y x j) (h : frame x t j=x j) :
    frame y t j=y j := by
  by_cases q : y j=x j
  · rw [Ruler.same (a:=j) (x:=y) (y:=x) (by
      intro i l
      by_cases a : i=j
      · rwa [a]
      exact e i (by omega)) t j (by omega),h,q]
  have z := (Ruler.front (show Rightmost y x j from ⟨q,e⟩) t).1
  rw [h] at z
  exact (show ∀ a b c : Bool, a≠c → b≠c → a=b by decide) _ _ _ z q

/-- Uniformity over the original written bit and the entire lower half-line.
    Both waiting time and gate are fixed before quantifying over y. -/
def Uniform (x : Row) (j : Int) (s t : Nat) (g : Gate) :=
  s<t ∧ ∀ y, East y (frame x s) j →
    frame y (t-s) j=y j ∧ g.Live (frame y (t-s)) j

theorem Persistent.uniform (h : Persistent x) (j : Int) (s : Nat) :
    ∃ t g, Uniform x j s t g := by
  obtain ⟨t,g,l,a,z⟩ := h.request j (frame x s j) (s+1)
  rw [show t=s+(t-s) by omega,Ruler.add] at a z
  exact ⟨t,g,l,fun y e => ⟨e.equal a,z.copy (e.later _)⟩⟩

theorem Uniform.actual (h : Uniform x j s t g) :
    frame x t j=frame x s j ∧ g.Live (frame x t) j := by
  have a := h.2 _ (fun _ _ => rfl)
  rw [←Ruler.add,show s+(t-s)=t by have := h.1;omega] at a
  exact a

theorem Uniform.opposite (h : Uniform x j s t g) (e : Rightmost y (frame x s) j) :
    let z := frame y (t-s)
    z j≠frame x t j ∧ g.pick z j=(!g.pick (frame x t) j) ∧
    (frame z g.delay (j-1)≠z (j-1) ↔ frame x (t+g.delay) (j-1)=frame x t (j-1)) := by
  have f := Ruler.front e (t-s)
  rw [←Ruler.add,show s+(t-s)=t by have := h.1;omega] at f
  rw [Ruler.add x t]
  exact ⟨f.1,h.actual.2.switch f,h.actual.2.difference f⟩

theorem Uniform.output (h : Uniform x j s t g) :
    frame x (t+g.delay) (j-1) =
      (frame x t (j-1) ^^ select (frame x s j)
        (g.left (frame x t) j) (g.right (frame x t) j)) := by
  rw [Ruler.add,h.actual.2.write,Gate.pick,h.actual.1]

structure Chain (x : Row) (j : Int) (start : Nat) where
  date : Nat → Nat
  read : Nat → Nat
  op : Nat → Gate
  first : date 0=start
  step : ∀ i, Uniform x (j-↑i) (date i) (read i) (op i)
  link : ∀ i, date (i+1)=read i+(op i).delay

theorem Persistent.chain (h : Persistent x) (j : Int) (s : Nat) : Nonempty (Chain x j s) := by
  let r (i : Int) (u : Nat) := Classical.choose (h.uniform i u)
  let a (i : Int) (u : Nat) := Classical.choose (Classical.choose_spec (h.uniform i u))
  let date : Nat → Nat := Nat.rec s fun i u => r (j-↑i) u+(a (j-↑i) u).delay
  exact ⟨⟨date,fun i => r (j-↑i) (date i),fun i => a (j-↑i) (date i),rfl,
    fun i => Classical.choose_spec (Classical.choose_spec (h.uniform (j-↑i) (date i))),fun _ => rfl⟩⟩

theorem Chain.order (c : Chain x j s) (i : Nat) : c.date i+4≤c.date (i+1) := by
  have r := (c.step i).1
  have l := (c.step i).actual.2.bounds.1
  rw [c.link]
  omega

/-- The physical target of each write is exactly the raw address at
    the next read. All three rows below occur on the same trajectory. -/
theorem Chain.next (c : Chain x j s) (i : Nat) :
    frame x (c.read (i+1)) (j-↑(i+1)) =
      frame x (c.read i+(c.op i).delay) (j-↑i-1) ∧
    frame x (c.read (i+1)) (j-↑(i+1)) =
      (frame x (c.read i) (j-↑i-1) ^^ (c.op i).pick (frame x (c.read i)) (j-↑i)) := by
  rw [(c.step (i+1)).actual.1,c.link,show j-↑(i+1)=j-↑i-1 by omega,Ruler.add]
  exact ⟨rfl,(c.step i).actual.2.write⟩

end Rule30.HiddenFollow.Running
