import Rule30.RingChoiceArray

/-!
Write or retain any k-bit value, with the zero word as the default.
The setup concatenates fixed-size fields, one per command, and leaves
the rest blank. Every command has its own read position. The program
can be chosen without knowing any of the values retained by holds.
-/
namespace Rule30.RingChoice
open RingScan
set_option Elab.async false
set_option maxHeartbeats 3500000
noncomputable section

abbrev Data (k : Nat) := {w : Word // w.length=k}
abbrev Code (k : Nat) := Option (Data k)
variable {k : Nat}

def latest (p : Nat → Code k) : Nat → Code k
  | 0 => p 0
  | i+1 => (p (i+1)).or (latest p i)

def value (p : Nat → Code k) (i : Nat) : Word := match latest p i with
  | some w => w.val
  | none => List.replicate k false

def load (p : List (Code k)) (i : Nat) : Code k := p[i]?.getD none

theorem last (p : Nat → Code k) (i : Nat) :
    (latest p i=none ∧ ∀ j≤i,p j=none) ∨
    ∃ j≤i,∃ w,latest p i=some w ∧ p j=some w ∧ ∀ m,j<m → m≤i → p m=none := by
  induction i with
  | zero =>
    rw [latest]
    cases h : p 0 with
    | none => exact .inl ⟨rfl,by intro j l;rw [show j=0 by omega,h]⟩
    | some w => exact .inr ⟨0,by omega,w,rfl,h,by intro;omega⟩
  | succ i ih =>
    rw [latest]
    cases h : p (i+1) with
    | some w => exact .inr ⟨i+1,by omega,w,rfl,h,by intro;omega⟩
    | none =>
      rcases ih with ⟨l,q⟩|⟨j,u,w,l,a,b⟩
      · refine .inl ⟨l,?_⟩
        intro j f
        by_cases r : j=i+1
        · exact r.symm ▸ h
        exact q j (by omega)
      refine .inr ⟨j,by omega,w,l,a,?_⟩
      intro m f g
      by_cases r : m=i+1
      · exact r.symm ▸ h
      exact b m f (by omega)

namespace Port
variable (g : Port single k)

def address (w : Data k) : Address k := Classical.choose (g.represent w.val w.property)
def commands (p : Nat → Code k) (i : Nat) := (p i).map g.address
def install (p : List (Code k)) := g.array (g.commands (load p))

theorem word (w : Data k) : g.message (g.address w)=w.val :=
  Classical.choose_spec (g.represent w.val w.property)

theorem literal (p : List (Code k)) (i j : Nat) (l : j<g.pitch) :
    g.install p (g.place i+j)=cell ((load p i).map g.address) j :=
  g.physical_cell _ _ _ l

theorem clipped (p : List (Code k)) (m : Nat) (h : g.place p.length≤m) :
    g.install p m=false := by
  apply g.finite _ p.length _ m h
  intro i l
  rw [commands,load,List.getElem?_eq_none l]
  rfl

theorem defaultWord {c : Nat → Task k} {i d : Nat} (z : ∀ j≤i,c j=none)
    (l : g.port i<d) (e : level k≤d) :
    g.read (row (g.array c)) i d=List.replicate k false := by
  have t := g.space
  have u := (g.room i).2
  have a : band (g.array c) dark 0 0 (g.port i+1) := by
    intro m b
    have p : m/g.pitch<i+1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by rw [Nat.mul_comm];exact Nat.lt_of_le_of_lt (Nat.le_of_lt_succ b) u)
    rw [Nat.zero_add,array,z _ (by omega)]
    rfl
  rw [read]
  conv => rhs; rw [←g.width_eq d]
  rw [List.map_eq_replicate_iff]
  intro v h
  obtain ⟨j,r,rfl⟩ := List.mem_map.mp h
  have p := early single (Nat.le_of_lt (g.limit (List.mem_reverse.mp r)))
  have q : lag (s:=single) j≤d := by unfold level at e;unfold lag;omega
  have y := observe (g.array c) d _ _ q l
  rw [atTime,Cascade.frame,Int.zero_add] at y
  have b := isolated (origin _ _) (origin _ _) a _ q (g.port i) (by omega)
  rw [Nat.zero_add] at b
  have v : passes dark (lag (s:=single) j)=dark := by
    conv => lhs;arg 1;rw [←dark_fixed (lag (s:=single) j)]
    exact reverse_cancel dark _
  rw [signal,y,b,v]
  rfl

theorem execute (p : List (Code k)) (i d : Nat) (l : g.port i<d) (e : level k≤d) :
    g.read (row (g.install p)) i d=value (load p) i := by
  rcases last (load p) i with ⟨v,q⟩|⟨j,z,w,v,f,h⟩
  · rw [value,v]
    apply g.defaultWord _ l e
    intro j t
    rw [commands,q _ t];rfl
  have a : Latest (g.commands (load p)) j i (g.address w) := by
    refine ⟨z,by rw [commands,f];rfl,?_⟩
    intro m t b
    rw [commands,h m t b];rfl
  rw [value,v,install,g.answer a l e,g.word]

theorem held (p : List (Code k)) (i : Nat) (h : p.length≤i) :
    value (load p) i=value (load p) p.length := by
  suffices latest (load p) i=latest (load p) p.length by rw [value,value,this]
  induction h with
  | refl => rfl
  | @step m h ih =>
    rw [latest,show load p (m+1)=none by
      rw [load,List.getElem?_eq_none (Nat.le.step h)];rfl]
    exact ih

end Port
end
end Rule30.RingChoice
