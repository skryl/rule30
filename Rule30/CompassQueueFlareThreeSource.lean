import Rule30.CompassQueueFlareThreeClock

/-! The literal three-phase source. A phase-zero one appends
a zero, a phase-one one appends a one, phase two is marked. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Triplet
open Pulse (Word)
open CTS (Config initial next)
open Focus.Path (plus)

open ForwardLoom.Switch.Three (program target)

def Quiet (s : Config program) := ¬Halts next target.marked s
def row (j : Nat) (w : Word) : Config program := ⟨⟨j%3,by change j%3<3;omega⟩,w⟩
def picked (j : Nat) (b : Bool) : Word :=
  if b then if j%3=0 then [false] else if j%3=1 then [true] else [] else []

def packets (j : Nat) : Word → Word
  | [] => []
  | b::w => picked j b ++ packets (j+1) w

def Seen (m j : Nat) : Word → Prop
  | [] => False
  | b::w => (j%3=m ∧ b=true) ∨ Seen m (j+1) w

theorem named (j : Nat) (w : Word) (a : Bool) :
    a∈packets j w ↔ Seen (if a then 1 else 0) j w := by
  induction w generalizing j with
  | nil => simp [packets,Seen]
  | cons b w ih =>
    rw [packets,List.mem_append,Seen,ih]
    have z : a∈picked j b ↔ j%3=(if a then 1 else 0) ∧ b=true := by
      unfold picked
      split
      · split
        · cases a <;> simp_all
        split <;> cases a <;> simp_all
      simp_all
    rw [z]

theorem nextQuiet (s : Config program) :
    Quiet s ↔ ¬target.marked s ∧ Quiet (next s) := by
  constructor
  · exact fun h => ⟨fun g => h ⟨0,g⟩,fun ⟨n,g⟩ => h ⟨n+1,g⟩⟩
  rintro ⟨g,h⟩ ⟨n,z⟩
  cases n
  · exact g z
  exact h ⟨_,z⟩

theorem later {s : Config program} (h : Quiet s) (n : Nat) :
    Quiet (iterateSource next s n) :=
  fun ⟨i,g⟩ => h ⟨n+i,by rw [plus];exact g⟩

theorem vacant (j : Nat) : Quiet (row j []) :=
  fun ⟨i,g⟩ => Queue.silent (p:=target) (c:=row j []) rfl i g

theorem modRow {i j : Nat} (w : Word) (e : i%3=j%3) : row i w=row j w := by
  unfold row
  congr 1
  apply Fin.ext
  exact e

theorem nextRow (j : Nat) (b : Bool) (w : Word) :
    next (row j (b::w))=row (j+1) (w++picked j b) := by
  cases b
  · simp [next,row,picked,program]
  simp [next,row,picked,program]

theorem first (j : Nat) (b : Bool) (w : Word) :
    target.marked (row j (b::w)) ↔ j%3 =2 ∧ b=true := by
  constructor
  · exact fun h => ⟨congrArg Fin.val h.1,Option.some.inj h.2⟩
  rintro ⟨e,rfl⟩
  exact ⟨Fin.ext e,rfl⟩

theorem pass (j : Nat) (w v : Word) :
    Quiet (row j (w++v)) ↔ ¬Seen 2 j w ∧
      Quiet (row (j+w.length) (v++packets j w)) := by
  induction w generalizing j v with
  | nil => simp [Seen,packets]
  | cons b w ih =>
    rw [List.cons_append,nextQuiet,first,nextRow,List.append_assoc,ih,
      packets,Seen,List.append_assoc,List.length_cons,
      show j+1+w.length=j+(w.length+1) by omega]
    exact ⟨fun ⟨a,c,d⟩ => ⟨fun h => h.elim a c,d⟩,
      fun ⟨h,d⟩ => ⟨fun a => h (.inl a),fun c => h (.inr c),d⟩⟩

theorem generation (j : Nat) (w : Word) :
    Quiet (row j w) ↔ ¬Seen 2 j w ∧ Quiet (row (j+w.length) (packets j w)) := by
  simpa using pass j w []

theorem noOne (j : Nat) (w : Word) (h : true∉w) : Quiet (row j w) := by
  induction w generalizing j with
  | nil => exact vacant _
  | cons b w ih =>
    cases b
    · rw [nextQuiet,first,nextRow]
      simp [picked]
      exact ih _ (by simpa using h)
    exact False.elim (h (by simp))

theorem iterate (j : Nat) (w v : Word) :
    iterateSource next (row j (w++v)) w.length=row (j+w.length) (v++packets j w) := by
  induction w generalizing j v with
  | nil => simp [iterateSource,packets]
  | cons b w ih =>
    rw [List.cons_append,List.length_cons,iterateSource,nextRow,List.append_assoc,ih,packets,
      List.append_assoc,show j+1+w.length=j+(w.length+1) by omega]

theorem earlier (j : Nat) (w v : Word) (e : ¬Seen 2 j w) :
    ∀ i<w.length,¬target.marked (iterateSource next (row j (w++v)) i) := by
  induction w generalizing j v with
  | nil => simp
  | cons b w ih =>
    rw [Seen,not_or] at e
    intro i hi
    rw [List.cons_append]
    cases i
    · rw [iterateSource,first]
      exact e.1
    rw [iterateSource,nextRow,List.append_assoc]
    exact ih _ _ e.2 _ (Nat.lt_of_succ_lt_succ hi)

theorem occurs (j : Nat) (w v : Word) (e : Seen 2 j w) :
    ∃ i<w.length,target.marked (iterateSource next (row j (w++v)) i) := by
  induction w generalizing j v with
  | nil => simp [Seen] at e
  | cons b w ih =>
    rw [List.cons_append,List.length_cons]
    rw [Seen] at e
    rcases e with g|g
    · exact ⟨0,by omega,(first ..).mpr g⟩
    obtain ⟨i,l,f⟩ := ih (j+1) (v++picked j b) g
    exact ⟨i+1,by omega,by rw [iterateSource,nextRow,List.append_assoc];exact f⟩

def Hit (a b c : Bool) (u : Word) :=
  c=true ∨ Seen 2 3 u ∨ (u.length%3=2 ∧ a=false ∧ b=true)

def Supported (u : Word) := u.length%3=2 ∧ ¬Seen 1 3 u

variable (a b c : Bool) (u : Word)

theorem direct : Seen 2 0 (a::b::c::u) ↔ c=true ∨ Seen 2 3 u := by
  simp [Seen]

theorem atEnd (l : u.length%3=2) :
    iterateSource next (initial program (false::true::c::u)) (u.length+3)=
      row 2 (true::packets 3 u) := by
  have h := iterate 0 (false::true::c::u) []
  rw [List.append_nil,List.nil_append] at h
  change iterateSource next (row 0 (false::true::c::u)) (false::true::c::u).length=_
  rw [h]
  rw [packets,packets,packets]
  simp [picked]
  apply modRow
  omega

theorem beforeEnd (e : ¬Seen 2 3 u) :
    ∀ i<u.length+3,
      ¬target.marked (iterateSource next (initial program (a::b::false::u)) i) := by
  have h := earlier 0 (a::b::false::u) [] (by rw [direct];simp [e])
  rw [List.append_nil] at h
  exact h

theorem sound (e : Hit a b c u) :
    ∃ i≤u.length+3,target.marked (iterateSource next (initial program (a::b::c::u)) i) := by
  have g (h : c=true ∨ Seen 2 3 u) :
      ∃ i≤u.length+3,target.marked (iterateSource next (initial program (a::b::c::u)) i) := by
    obtain ⟨i,l,p⟩ := occurs 0 (a::b::c::u) [] ((direct ..).mpr h)
    rw [List.append_nil] at p
    exact ⟨i,Nat.le_of_lt l,p⟩
  rcases e with h|h|⟨l,rfl,rfl⟩
  · exact g (.inl h)
  · exact g (.inr h)
  exact ⟨_,Nat.le_refl _,by rw [atEnd c u l,first];decide⟩

theorem language (e : Supported u) :
    Halts next target.marked (initial program (a::b::c::u)) ↔ Hit a b c u := by
  refine ⟨?_,fun h => let ⟨i,_,p⟩ := sound a b c u h;⟨i,p⟩⟩
  intro h
  apply Classical.byContradiction
  intro g
  have nd : ¬Seen 2 0 (a::b::c::u) := by
    rw [direct]
    exact fun x => g (x.imp id Or.inl)
  have z : true∉packets 3 u := fun t => e.2 ((named 3 u true).mp t)
  have v : (0+(a::b::c::u).length)%3=2%3 := by
    have l := e.1
    simp only [List.length_cons]
    omega
  suffices Quiet (row 0 (a::b::c::u)) from this h
  rw [generation,modRow _ v]
  refine ⟨nd,?_⟩
  rw [packets,packets,packets]
  cases a <;> cases b <;> simp [picked]
  · exact noOne _ _ z
  · exact False.elim (g (.inr (.inr ⟨e.1,rfl,rfl⟩)))
  · exact noOne _ _ (by simp [z])
  rw [nextQuiet,first,nextRow,show picked 2 false=[] by rfl,List.append_nil]
  refine ⟨by decide,?_⟩
  rw [nextQuiet,first,nextRow,show picked 3 true=[false] by rfl]
  exact ⟨by decide,noOne _ _ (by simp [z])⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Triplet
