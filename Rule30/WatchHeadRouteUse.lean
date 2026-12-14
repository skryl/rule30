import Rule30.WatchHeadRouteWrite

/-!
Consuming the selected write. S starts high, so on the second sweep
the early read depends on the record just changed, for *both* possible
choices. The other record is intact. A downstream scratch register
also responds to the selected value on this sweep. No intervention
is required in the ordinary orbit.
-/
namespace Rule30.HeadRoute.Pair
open Ruler (frame add)

def target (s : Data) : Int := if s.g then -27 else -29
def neighbor (s : Data) : Int := if s.g then -29 else -27
def scratch (s : Data) : Int := if s.g then -30 else -31

def chosen (s : Data) := if s.g then s.y else s.z
def other (s : Data) := if s.g then s.z else s.y
def result (s : Data) := if s.g then s.w else s.v

variable {s : Data} {x : Row}

theorem Config.sites (h : Config s x) :
    x (target s)=chosen s ∧ x (neighbor s)=other s ∧ x (scratch s)=result s := by
  obtain ⟨y,_,z,w,v⟩ := h.values
  cases p : s.g <;> simp [target,chosen,neighbor,other,scratch,result,p,y,z,w,v]

private theorem first (s : Data) :
    chosen (advance s)=(!chosen s) ∧ other (advance s)=other s := by
  obtain ⟨a,b,y,t,z,w,v⟩ := s
  decide +revert +kernel

theorem Config.update (h : Config s x) :
    let y := frame x 2048
    y (target s)=(!x (target s)) ∧ y (neighbor s)=x (neighbor s) := by
  dsimp only
  rw [h.sites.1,h.sites.2.1]
  exact ⟨h.step.sites.1.trans (first s).1,h.step.sites.2.1.trans (first s).2⟩

private theorem used (s : Data) (start : s.s=true) :
    let r := advance s
    let p := r.z ^^ (!r.y || r.s)
    p=((!chosen r) ^^ (s.g && other r)) ∧
    result (advance r)=(result r ^^ (if s.g then p else r.w ^^ r.y ^^ p)) := by
  obtain ⟨a,b,y,t,z,w,v⟩ := s
  decide +revert +kernel

/-- The newly written value is present up to a known XOR at a
physical cell 15 ticks into the next sweep. That read also describes
the change of a scratch register. -/
theorem Config.use (h : Config s x) (start : s.s=true) :
    let y := frame x 2048
    let p := frame y 15 (-29)
    p=((!y (target s)) ^^ (s.g && y (neighbor s))) ∧
    frame y 2048 (scratch s)=(y (scratch s) ^^
      (if s.g then p else y (-30) ^^ y (-27) ^^ p)) := by
  dsimp only
  have y := h.step
  rw [y.read.2,show target s=target (advance s) by rfl,
    show neighbor s=neighbor (advance s) by rfl,
    show scratch s=scratch (advance s) by rfl,
    y.sites.1,y.sites.2.1,y.sites.2.2,y.values.1,y.values.2.2.2.1]
  exact ⟨(used s start).1,y.step.sites.2.2.trans (used s start).2⟩

/-- Alter just the record addressed by this command. -/
def edit (s : Data) (x : Row) : Row := fun j => if j=target s then !x j else x j

def revise (s : Data) := {s with y := s.y ^^ s.g,z := s.z ^^ !s.g}

private theorem mask (s : Data) :
    word (revise s)=word s ^^^ 2^(if s.g then 4 else 2) := by
  obtain ⟨a,b,y,t,z,w,v⟩ := s
  decide +revert +kernel

theorem Config.edit (h : Config s x) : Config (revise s) (Pair.edit s x) := by
  intro i
  rw [mask,Nat.testBit_xor,h,Nat.testBit_two_pow,Pair.edit,target]
  cases p : s.g
  · simp only [Bool.false_eq_true,↓reduceIte]
    by_cases u : i=2
    · subst i;simp
    simp [u,Ne.symm u,show -31+↑i≠(-29:Int) by omega]
  simp only [↓reduceIte]
  by_cases u : i=4
  · subst i;simp
  simp [u,Ne.symm u,show -31+↑i≠(-27:Int) by omega]

private theorem sensitive (s : Data) (start : s.s=true) :
    let r := advance s
    let m := revise r
    (m.z ^^ (!m.y || m.s))=(!(r.z ^^ (!r.y || r.s))) ∧
    result (advance m)=(!result (advance r)) := by
  obtain ⟨a,b,y,t,z,w,v⟩ := s
  decide +revert +kernel

/-- A second, independent diagnostic. Alter only the selected
record at the handover. This reverses the next early read and
changes a different cell at the next sweep boundary. -/
theorem Config.depend (h : Config s x) (start : s.s=true) :
    let y := frame x 2048
    let z := Pair.edit s y
    frame z 15 (-29)=(!frame y 15 (-29)) ∧
    frame z 2048 (scratch s)=(!frame y 2048 (scratch s)) := by
  dsimp only
  have m : Config (revise (advance s)) (Pair.edit s (frame x 2048)) := h.step.edit
  rw [m.read.2,h.step.read.2]
  have q : frame (Pair.edit s (frame x 2048)) 2048 (scratch s)=
      result (advance (revise (advance s))) := m.step.sites.2.2
  have v : frame (frame x 2048) 2048 (scratch s)=result (advance (advance s)) :=
    h.step.step.sites.2.2
  rw [q,v]
  exact sensitive s start

end Rule30.HeadRoute.Pair
