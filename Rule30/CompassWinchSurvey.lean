import Rule30.CompassWinchContact

/-!
On a write, the sole pair continues through every survivor and the
empty indication. The three-state flag distinguishes zero survivors,
one survivor and all longer scans. One further strict search measures
the whole scale in rightward ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Winch

open Queue (launch)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk stage scale level)
open Trident (Bank Step Read)

inductive Survey (d : Nat) : Desk → Bank → Desk → Bank → Nat → Prop
  | last {a u b v} : Read d a u none b v → Survey d a u b v 0
  | next {a u b v c z j bit} : Read d a u (some bit) b v →
      Survey d b v c z j → Survey d a u c z (min 2 (j+1))

variable {p : Program} {w r : Word} {a b c : Desk} {u v z : Bank} {d i j n : Nat}
  {bit : Bool}

theorem Survey.unique (f : Survey d a u b v i) (g : Survey d a u c z j) :
    b=c ∧ v=z ∧ i=j := by
  induction f generalizing c z j with
  | last r =>
    cases g with
    | last t =>
      obtain ⟨_,rfl,rfl⟩ := read_unique r t
      exact ⟨rfl,rfl,rfl⟩
    | next t _ => have := (read_unique r t).1;contradiction
  | next r _ ih =>
    cases g with
    | last t => have := (read_unique r t).1;contradiction
    | next t k =>
      obtain ⟨_,rfl,rfl⟩ := read_unique r t
      obtain ⟨rfl,rfl,rfl⟩ := ih k
      exact ⟨rfl,rfl,rfl⟩

theorem step_forward (f : Step d a u b v i) : a.time≤b.time := by
  obtain ⟨_,_,_,_,e,_⟩ := f
  by_cases q : b.time<a.time
  · have := ForwardLocal.less d q;omega
  omega

theorem read_forward {x : Option Bool} (f : Read d a u x b v) : a.time≤b.time := by
  cases f with
  | one f => exact step_forward f
  | zero f g | empty f g => exact Nat.le_trans (step_forward f) (step_forward g)

theorem Survey.forward (f : Survey d a u b v i) : a.time≤b.time := by
  induction f with
  | last r => exact read_forward r
  | next r _ ih => exact Nat.le_trans (read_forward r) ih

theorem Good.pop (g : Good p w a u) (h : launch 0 w+a.time=stage n (bit::r)) :
    ∃ b v, Read (width p) a u (some bit) b v ∧ Good p w b v ∧
      launch 0 w+b.time=stage (n+1) r := by
  obtain ⟨b,f,_,i⟩ := (fast p w).toFollows.pop
    (n:=n) (late:=false) (bit:=bit) (w:=r) g.ready h
  obtain ⟨v,q,l⟩ := g.read f
  exact ⟨b,v,q,l,i⟩

theorem Good.empty (g : Good p w a u) (h : launch 0 w+a.time=stage n []) :
    ∃ b v, Read (width p) a u none b v ∧ Good p w b v ∧
      launch 0 w+b.time=8*scale n [] := by
  obtain ⟨b,f,_,i⟩ := (fast p w).toFollows.endmark (n:=n) (late:=false) g.ready h
  obtain ⟨v,q,l⟩ := g.read f
  exact ⟨b,v,q,l,i⟩

theorem Good.survey (g : Good p w a u) (h : launch 0 w+a.time=stage n r) :
    ∃ b v, Survey (width p) a u b v (min 2 r.length) ∧ Good p w b v ∧
      launch 0 w+b.time=8*scale n r := by
  induction r generalizing a u n with
  | nil =>
    obtain ⟨b,v,f,l,i⟩ := g.empty h
    exact ⟨b,v,.last f,l,i⟩
  | cons bit r ih =>
    obtain ⟨b,v,f,l,i⟩ := g.pop h
    obtain ⟨c,z,m,y,k⟩ := ih l i
    rw [scale,ForwardBounce.level_pop,List.length_cons,
      show min 2 (r.length+1)=min 2 (min 2 r.length+1) by omega]
    exact ⟨c,z,.next f m,y,k⟩

end Rule30.Rotor.Front.Pair.Compass.Winch
