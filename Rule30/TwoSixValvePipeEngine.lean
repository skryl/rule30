import Rule30.TwoSixValvePipeFlow

/-!
One externally clocked update per physical tick. The controller
holds the program table, one label, two positions and the current
line. No history or next digit list is an input to Dispatch.
-/
namespace Rule30.Two.Six.Valve.Pipe
open Ray (Table Label)
open Ray.Field (Board)
open Log (Holds address)

structure Unit (m : Nat) where
  port : Port
  pc : Label m
  first : Nat
  digits : Nat

variable {m : Nat} {s : Board} {p : Table m} {u v z : Unit m}

def plain : Delay := fun _ _ => 0

def command (s : Board) (p : Table m) (u : Unit m) :=
  branch s u.port p u.pc u.first

def Dispatch (s : Board) (p : Table m) (u v : Unit m) :=
  let q := command s p u
  ∃ b r, Pass s plain u.port (Grid.block p q.1) b ∧
    Flow s (Ray.ROM.length m) q.2 b 0 u.first u.digits r ∧
    v=⟨r,q.1,u.first+u.digits+(m+3),u.digits+1⟩

theorem Dispatch.unique (h : Dispatch s p u v) (g : Dispatch s p u z) : v=z := by
  obtain ⟨a,b,f,r,rfl⟩ := h
  obtain ⟨c,d,k,t,rfl⟩ := g
  rw [←f.unique k] at t
  rw [r.unique t]

variable (p : Table m) (c : Ray.State m)

def active (n : Nat) := iterateSource (Finite.step p) (Finite.initial c) n
def unit (n : Nat) : Unit m :=
  let u := (Grid.state p c n).layout
  ⟨checkpoint p c n,(active p c n).1,u.count-u.width,u.width⟩

theorem data_at (n : Nat) :
    let q := unit p c n
    let t := Grid.date p c n
    let xs := (active p c n).2
    ∃ w, Holds ((source p c).after t) (Ray.ROM.length m) (w++xs) ∧
      q.first=w.length ∧ q.digits=xs.length ∧
      Grid.frontier c n=address (Ray.ROM.length m) (w++xs).length := by
  have f := (Grid.ready p c n).fit
  obtain ⟨w,_,g⟩ := f.active.ready.data.old
  have t := f.count.trans g.limit
  let z := active p c n
  change Holds _ _ (w++Log.raw z) at g
  change _=(w++Log.raw z).length at t
  rw [Log.raw,←List.append_assoc,Grid.installed] at g
  rw [Log.raw,←List.append_assoc] at t
  dsimp only [unit]
  refine ⟨_,g,?_,f.width,?_⟩
  · rw [t,f.width,List.length_append];exact Nat.add_sub_cancel _ _
  rw [Grid.frontier,←(Grid.layout p c n).1,t]

theorem low (n : Nat) :
    Log.cell ((source p c).after (Grid.date p c n)) (Ray.ROM.length m)
      (unit p c n).first=data (active p c n).2 0 := by
  obtain ⟨w,g,x,_,_⟩ := data_at p c n
  have a : 0<(active p c n).2.length := (Grid.ready p c n).fit.active.ready.data.ok.1
  rw [x,g.word _ (by simp [a]),List.getElem_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self,data,List.getElem?_eq_getElem a,Option.getD_some]

theorem decision (n : Nat) :
    command (source p c) p (unit p c n)=(Grid.state p c n).layout.command := by
  have a := (Grid.ready p c n).fit
  have x := low p c n
  have g := a.active.ready.data.ok.2 0
  have t := enough c n
  rw [command,show (unit p c n).port=station (source p c) (Grid.frontier c n)
    (Grid.date p c n) from rfl,selected (s:=source p c) (Valve.calibrated _) (by omega) p _
      (by rw [x];exact g),x,a.move]
  rfl

theorem progress (n : Nat) :
    let q := unit p c n
    let t := (Grid.state p c n).layout.command
    unit p c (n+1)=⟨checkpoint p c (n+1),t.1,q.first+q.digits+(m+3),q.digits+1⟩ := by
  have h := Grid.ready p c n
  have g : (Grid.state p c n).layout.width≤(Grid.state p c n).layout.count := by
    obtain ⟨w,_,a⟩ := h.fit.active.ready.data.old
    rw [h.fit.width,h.fit.count,a.limit]
    simp only [Log.raw,List.length_append];omega
  have t : (active p c (n+1)).1=(Grid.state p c n).layout.command.1 := by
    rw [active,Log.next_step,h.fit.move]
    rfl
  dsimp only [unit]
  rw [t,show Grid.state p c (n+1)=Grid.step (Grid.state p c n) false from Log.next_step ..,
    Grid.letters,Grid.width]
  congr 1
  omega

end Rule30.Two.Six.Valve.Pipe
