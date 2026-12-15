import Rule30.CompassGrowthCounterStoredLoop

/-!
Alter one completed output of any program. The changed row is
decoded afresh, with the same fixed observer and no copy of the
table supplied to either continuation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored
open Ruler (frame add)
open Scale.Fresh (Ready)

def write (v : Window) (b : Bool) : Window :=
  ⟨replace v.data (port v) b,v.bound⟩

def flip (v : Window) := write v (!bit v)

variable {k : Nat} {p : Program k} {c : State k} {u : Window}

theorem inject {c d : State k} : Job.mk k p c=Job.mk k p d ↔ c=d := by
  constructor <;> intro h <;> cases h <;> rfl

theorem Live.changed (h : Live p c u) :
    let v := post u
    let w := flip v
    let j := port v
    w.width=v.width ∧ port w=j ∧
      w.data j=(!v.data j) ∧ (∀ i, i≠j → w.data i=v.data i) ∧
      report v=⟨k,p,c⟩ ∧ report w=⟨k,p,c⟩ ∧
      relay v=⟨k,p,Two.step p c⟩ ∧ relay w=⟨k,p,update p c (!expected p c)⟩ ∧
      (relay w≠relay v ↔ distinct p c) := by
  obtain ⟨a,b,r,_,_⟩ := h.observe
  obtain ⟨d,_,e,_,_⟩ := h.selected (!bit (post u))
  have j : flip (post u)=set u (!bit (post u)) := rfl
  rw [←j] at d e
  have f : flip (post u)=Table.setBit (program p) u (!Table.signal (program p) u) := by
    rw [j,h.setBit,h.signal]
  rw [b] at e
  obtain ⟨g,t,z,y,_⟩ := Holds.flip h
  refine ⟨?_,?_,?_,?_,a,d,r,e,?_⟩
  · rw [f]
    exact g
  · rw [f,port,h.lookup,port,h.access]
    exact t
  · rw [f,port,h.access]
    exact z
  · rw [f,port,h.access]
    exact y
  rw [e,r,ne_eq,inject]
  exact contrast p c

theorem Live.persist (h : Live p c u) (b : Bool) (n : Nat) :
    let v := write (post u) b
    let r := move v
    let a := post (state r n)
    let t := jump v+elapsed r n+1
    let d := source p (update p c b) n
    n+1<t ∧ a.data=frame v.data t ∧ report a=⟨k,p,d⟩ ∧
      bit a=expected p d ∧ (alarm a=true ↔ Two.stopped p d) := by
  obtain ⟨_,_,_,_,l,g⟩ := h.selected b
  obtain ⟨e,r,f,_,j,_⟩ := g.visits n
  have y := (g.trajectory n).2.2
  change 0<jump (write (post u) b) at l
  change n≤elapsed (move (write (post u) b)) n at y
  refine ⟨by omega,?_,r,f,j⟩
  rw [Nat.add_assoc,add]
  exact e

theorem rejected (p : Program k) (c : State k) (n : Nat) :
    let v := visit (input p c) n
    accepts v=true ∧ accepts (flip v)=false := by
  let u := state (initial p c) n
  have g : Live p (source p c n) u := ((installed p c).trajectory n).1
  have a := Fast.rejected (program p) (save p c) n
  have e : u=Fast.state (program p) (initial p c) n := ((installed p c).paths n).1
  have f : flip (post u)=Table.setBit (program p) u (!Table.signal (program p) u) := by
    change set u _=_
    rw [g.setBit,g.signal]
  rw [visit,started]
  change accepts (post u)=true ∧ accepts (flip (post u))=false
  rw [f,accepts,g.access,accepts,g.lookup,e]
  exact ⟨a.1,a.2.1⟩

theorem switch (p : Program k) (c : State k) (n : Nat) :
    let v := visit (input p c) n
    let w := flip v
    let d := source p c n
    let j := port v
    w.data j=(!v.data j) ∧ (∀ i, i≠j → w.data i=v.data i) ∧
      report v=⟨k,p,d⟩ ∧ report w=⟨k,p,d⟩ ∧
      (relay w≠relay v ↔ distinct p d) ∧
      accepts v=true ∧ accepts w=false ∧
      (∀ b m, let z := write v b
              let r := move z
              let a := post (state r m)
              let t := jump z+elapsed r m+1
              let s := source p (update p d b) m
              m+1<t ∧ a.data=frame z.data t ∧ report a=⟨k,p,s⟩ ∧
                bit a=expected p s ∧ (alarm a=true ↔ Two.stopped p s)) := by
  have h : Live p (source p c n) (state (start (input p c)) n) := by
    rw [started];exact ((installed p c).trajectory n).1
  obtain ⟨_,_,e,f,a,g,_,_,j⟩ := h.changed
  obtain ⟨y,z⟩ := rejected p c n
  exact ⟨e,f,a,g,j,y,z,h.persist⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored
