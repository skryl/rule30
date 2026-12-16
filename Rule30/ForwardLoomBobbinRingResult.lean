import Rule30.ForwardLoomBobbinRingErase

/-! Four consecutive generated links, renewed indefinitely.
High NOR acts at phase three and places the last high of a fixed
later writer precisely at the next selector. Suppressing that NOR
alone moves that very high to phase two and leaves a low instead. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring
set_option Elab.async false
open HiddenTile.Ivy.Fifo (Word line)

def visit (l : Bank) (i : Index) (s : Nat) := s+(work l+port i)
def emit (l : Bank) (i : Index) (s : Nat) := s+(work l+writer i)
def arrival (l : Bank) (i : Index) (c : Pair) (t : Nat) := t+(work l+due i c)

structure Link (x : Word) (l : Bank) (i : Index) (c : Pair) (s t : Nat) : Prop where
  current : field x (visit l i s)=some (answer c)
  selector : phase (visit l i s)=3
  subsequent : visit l i s < emit l i s
  common : phase (emit l i s)=kind i
  packet : Route x (emit l i s) t (work l+cursor i c)
  read : field x (arrival l i c t)=some true
  phaseBy : phase (arrival l i c t)=3 ↔ answer c=true
  enters : arrival l i c t=visit l (i+1) t ↔ answer c=true
  renewed : field x (visit l (i+1) t)=some (answer c)

theorem generate {x : Word} {l r : Bank} {c : Pair} {i : Index} {s : Nat}
    (h : Visible x (l++c::r) i s) :
    Link x l i c s (s+(work (l++c::r)+cost i)) := by
  obtain ⟨a,b⟩ := select h
  obtain ⟨f,g⟩ := reply h
  have u := turn h
  refine ⟨a,b,?_,g,f,?_,?_,?_,(select u).1⟩
  · have := (dates i).1
    unfold visit emit
    omega
  · rw [arrival,due,←Nat.add_assoc (work l)]
    apply f.read
    rw [g]
    exact (dates i).2.2.2.2.1
  · rw [arrival,phases u.atPhase]
    exact (next i c).2
  · rw [arrival,visit,Nat.add_left_cancel_iff,Nat.add_left_cancel_iff]
    exact (next i c).1

theorem chain (l r : Bank) (c : Pair) (n : Nat) :
    let w := l++c::r
    Link (seed w) l (stage n) c (time w n) (time w (n+1)) :=
  generate (runs (l++c::r) n)

def Missing (x : Word) (l : Bank) (i : Index) (s t : Nat) :=
  ∃v,line source x (visit l i s)=true::v ∧
    ∀y,line source y (visit l i s)=false::v →
      ∃m,Route y (emit l i s) t m ∧ t+(m+child i)+1=visit l (i+1) t ∧
      field y (t+(m+child i))=some true ∧ phase (t+(m+child i))=2 ∧
      field y (visit l (i+1) t)=some false

theorem suppress {x : Word} {l r : Bank} {c : Pair} {i : Index} {s : Nat}
    (h : Visible x (l++c::r) i s) (high : answer c=true) :
    Missing x l i s (s+(work (l++c::r)+cost i)) := by
  have w := generate h
  obtain ⟨a,b,_⟩ := locate i l r c
  rw [high] at a
  have m := w.packet
  rw [←pageSize] at m
  have e : work l+port i < work l+writer i := Nat.add_lt_add_left (dates i).1 _
  obtain ⟨v,d,f⟩ := editBefore h.atWord a w.selector e b m
  rw [pageSize] at f
  refine ⟨v,d,?_⟩
  intro y hy
  obtain ⟨k,g,z⟩ := f y hy
  let t := s+(work (l++c::r)+cost i)
  have p := w.enters.mpr high
  have q : t+(k+child i)+1=visit l (i+1) t := by
    rw [←p,arrival,due]
    unfold t
    omega
  have w1 : phase (s+(work l+writer i))=kind i := w.common
  have v1 := (dates i).2.2.2.2
  rw [←w1] at v1
  refine ⟨k,z,q,z.read v1.1,?_,?_⟩
  · have q1 : phase (visit l (i+1) t)=3 := (select (turn h)).2
    rw [←q,phase.add] at q1
    exact (by decide : ∀p : Digit,p+1=3 → p=2) _ q1
  rw [←q,Nat.add_assoc t,Nat.add_assoc k]
  exact z.read v1.2

theorem fault (l r : Bank) (n : Nat) :
    let w := l++(false,false)::r
    Missing (seed w) l (stage n) (time w n) (time w (n+1)) :=
  suppress (runs (l++(false,false)::r) n) rfl

theorem restart (l r : Bank) (n : Nat) :
    let w := l++(false,false)::r
    let d := visit l (stage n) (time w n)
    let e := visit l (stage (n+1)) (time w (n+1))
    ∃y v,line source (seed w) d=true::v ∧ line source y d=false::v ∧
      field (seed w) e=some true ∧ field y e=some false := by
  let w := l++(false,false)::r
  let d := visit l (stage n) (time w n)
  obtain ⟨v,h,f⟩ := fault l r n
  have a := (Spool.restart (false::v) d 0).1
  obtain ⟨_,_,_,_,_,b⟩ := f _ a
  exact ⟨_,v,h,a,(chain l r (false,false) n).renewed,b⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring
