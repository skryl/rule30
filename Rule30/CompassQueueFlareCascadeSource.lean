import Rule30.CompassQueueFlareCascadeClock

/-! The literal three-phase source. A phase-zero one appends
100, a phase-one one appends a one, phase two is marked. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade
open Pulse (Word)
open CTS (Config initial next)
open Focus.Path (plus)

open ForwardLoom.Switch.Cascade (program target)

def Quiet (s : Config program) := ¬Halts next target.marked s
def row (j : Nat) (w : Word) : Config program := ⟨⟨j%3,by change j%3<3;omega⟩,w⟩
def picked (j : Nat) (b : Bool) : Word :=
  if b then if j%3=0 then [true,false,false] else if j%3=1 then [true] else [] else []

def packets (j : Nat) : Word → Word
  | [] => []
  | b::w => picked j b ++ packets (j+1) w

def Seen (m j : Nat) : Word → Prop
  | [] => False
  | b::w => (j%3=m ∧ b=true) ∨ Seen m (j+1) w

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

def End (j : Nat) (w : Word) := (j+w.length)%3

def Win (j : Nat) (w : Word) (n : Nat) :=
  ∃ i≤n,target.marked (iterateSource next (row j w) i)

theorem seenAppend (m j : Nat) (w v : Word) :
    Seen m j (w++v) ↔ Seen m j w ∨ Seen m (j+w.length) v := by
  induction w generalizing j with
  | nil => simp [Seen]
  | cons b w ih =>
    rw [List.cons_append,Seen,Seen,ih,List.length_cons,
      show j+1+w.length=j+(w.length+1) by omega,or_assoc]

theorem direct (j : Nat) (w : Word) (h : Seen 2 j w) : Win j w w.length := by
  obtain ⟨i,l,m⟩ := occurs j w [] h
  rw [List.append_nil] at m
  exact ⟨i,Nat.le_of_lt l,m⟩

theorem now (j : Nat) (w : Word) (h : j%3=2) (n : Nat) : Win j (true::w) n :=
  ⟨0,Nat.zero_le n,(first ..).mpr ⟨h,rfl⟩⟩

theorem Win.later {i : Nat} {w : Word} {n k : Nat} (h : Win i w n)
    (l : n≤k) : Win i w k := by
  obtain ⟨a,g,m⟩ := h
  exact ⟨a,Nat.le_trans g l,m⟩

theorem pop {j : Nat} {w : Word} {n k : Nat} (b : Bool)
    (h : Win (j+1) (w++picked j b) n) (l : n<k) : Win j (b::w) k := by
  obtain ⟨a,g,m⟩ := h
  exact ⟨a+1,by omega,by rw [iterateSource,nextRow];exact m⟩

theorem two (j : Nat) (w : Word) (d : End j w=2) (a : true∈w) :
    Win j w (w.length+3) := by
  induction w generalizing j with
  | nil => simp at a
  | cons b w ih =>
    unfold End at d
    rw [List.length_cons] at d ⊢
    cases b
    · apply pop false (n:=w.length+3) _ (by omega)
      rw [show picked j false=[] by rfl,List.append_nil]
      exact ih _ (by unfold End;omega) (by simpa using a)
    by_cases e : j%3=2
    · exact now _ _ e _
    have p : Seen 2 (j+1) (w++picked j true) := by
      rw [seenAppend]
      right
      have h : (j+1+w.length)%3=2 := by omega
      rcases show j%3=0 ∨ j%3=1 by omega with l|l <;> simp [picked,l,Seen,h]
    apply pop true (direct _ _ p)
    rw [List.length_append]
    have l : (picked j true).length≤3 := by
      unfold picked
      split
      · split
        · decide
        split <;> decide
      decide
    omega

theorem progress (j : Nat) (w v : Word) (h : Seen 1 j w) :
    Win j (w++v) w.length ∨
      ∃ t≤w.length, ∃ k z, iterateSource next (row j (w++v)) t=row k z ∧
        true∈z ∧ End k z=(End j (w++v)+1)%3 ∧ z.length≤(w++v).length+2*w.length := by
  induction w generalizing j v with
  | nil => simp [Seen] at h
  | cons b w ih =>
    rw [List.cons_append,List.length_cons]
    by_cases stop : j%3=1 ∧ b=true
    · obtain ⟨l,rfl⟩ := stop
      right
      refine ⟨1,by omega,j+1,(w++v)++[true],?_,by simp,?_,?_⟩
      · rw [iterateSource,iterateSource,nextRow,show picked j true=[true] by simp [picked,l]]
      · simp only [End,List.length_append,List.length_cons,List.length_nil]
        omega
      simp;omega
    rw [Seen] at h
    have a : (picked j b).length=0 ∨ (picked j b).length=3 := by
      cases b
      · exact .inl rfl
      simp only [Bool.true_eq, and_true] at stop
      by_cases d : j%3=0 <;> simp [picked,d,stop]
    rcases ih (j+1) (v++picked j b) (h.resolve_left stop) with e|⟨t,l,k,z,m,y,d,r⟩
    · left
      rw [←List.append_assoc] at e
      exact pop b e (by omega)
    right
    refine ⟨t+1,by omega,k,z,?_,y,?_,?_⟩
    · rw [iterateSource,nextRow,List.append_assoc,m]
    · rw [d]
      simp only [End,List.length_append,List.length_cons]
      omega
    simp only [List.length_append,List.length_cons] at r ⊢
    omega

theorem leads {j : Nat} {w z : Word} {i k n : Nat}
    (a : iterateSource next (row j w) i=row k z) (h : Win k z n) : Win j w (i+n) := by
  obtain ⟨t,l,f⟩ := h
  exact ⟨i+t,by omega,by rw [Focus.Path.plus,a];exact f⟩

theorem oneSeen (j : Nat) (w : Word) (d : End j w=1) (h : Seen 1 j w) :
    Win j w (4*w.length+3) := by
  have p := progress j w [] h
  rw [List.append_nil] at p
  rcases p with z|⟨i,l,k,v,e,a,g,f⟩
  · exact z.later (by omega)
  rw [d] at g
  exact (leads e (two k v g a)).later (by omega)

theorem one (j : Nat) (w : Word) (d : End j w=1) (a : true∈w) :
    Win j w (4*w.length+12) := by
  induction w generalizing j with
  | nil => simp at a
  | cons b w ih =>
    unfold End at d
    rw [List.length_cons] at d ⊢
    cases b
    · apply pop false (n:=4*w.length+12) _ (by omega)
      rw [show picked j false=[] by rfl,List.append_nil]
      exact ih _ (by unfold End;omega) (by simpa using a)
    by_cases h : j%3=1
    · exact (oneSeen j (true::w) d (by rw [Seen];exact .inl ⟨h,rfl⟩)).later (by simp)
    by_cases e : j%3=2
    · exact now _ _ e _
    have l : j%3=0 := by omega
    apply pop true (n:=4*(w.length+3)+3) _ (by omega)
    rw [show picked j true=[true,false,false] by simp [picked,l],
      show w.length+3=(w++[true,false,false]).length by simp]
    apply oneSeen
    · simp [End];omega
    rw [seenAppend]
    right;rw [Seen];exact .inl ⟨by omega,rfl⟩

theorem zero (j : Nat) (w : Word) (d : End j w=0) (h : Seen 1 j w) :
    Win j w (13*w.length+12) := by
  have p := progress j w [] h
  rw [List.append_nil] at p
  rcases p with z|⟨i,l,k,v,e,a,g,f⟩
  · exact z.later (by omega)
  rw [d] at g
  exact (leads e (one k v g a)).later (by omega)

def Stable (j : Nat) (w : Word) := End j w=0 ∧ ¬Seen 1 j w ∧ ¬Seen 2 j w

theorem stable (j : Nat) (w : Word) (h : Stable j w) : Quiet (row j w) := by
  rintro ⟨i,g⟩
  induction i generalizing j w with
  | zero =>
    cases w with
    | nil => exact vacant j ⟨0,g⟩
    | cons b w => exact h.2.2 (by rw [Seen];exact .inl ((first ..).mp g))
  | succ i ih =>
    cases w with
    | nil => exact vacant j ⟨i+1,g⟩
    | cons b w =>
      rw [iterateSource,nextRow] at g
      apply ih _ _ _ g
      obtain ⟨d,f,t⟩ := h
      rw [Seen,not_or] at f t
      have y : (j+1+w.length)%3=0 := by unfold End at d;rw [List.length_cons] at d;omega
      rcases b with _|_
      · exact ⟨by simp [End,picked,y],by simpa [picked] using f.2,by simpa [picked] using t.2⟩
      have z : j%3=0 := by
        have u := f.1
        have v := t.1
        simp only [and_true] at u v
        omega
      refine ⟨?_,?_,?_⟩
      · simp [End,picked,z];omega
      · rw [seenAppend]
        simp [f.2,y,picked,z,Seen]
      rw [seenAppend]
      simp [t.2,y,picked,z,Seen]

def Test (j : Nat) (w : Word) :=
  Seen 1 j w ∨ Seen 2 j w ∨ (End j w≠0 ∧ true∈w)

theorem seenTrue (m j : Nat) (w : Word) (h : Seen m j w) : true∈w := by
  induction w generalizing j with
  | nil => simp [Seen] at h
  | cons b w ih =>
    rw [Seen] at h
    rcases h with ⟨_,rfl⟩|h
    · simp
    exact List.mem_cons_of_mem b (ih _ h)

theorem byBound (j : Nat) (w : Word) (h : Test j w) : Win j w (13*w.length+12) := by
  by_cases m : Seen 2 j w
  · exact (direct j w m).later (by omega)
  by_cases d : End j w=0
  · apply zero j w d
    exact h.resolve_right (fun z => z.elim m (fun t => t.1 d))
  have a : true∈w := h.elim (seenTrue 1 j w) (fun z => z.elim (seenTrue 2 j w) And.right)
  have l : End j w<3 := Nat.mod_lt _ (by decide)
  rcases show End j w=1 ∨ End j w=2 by omega with g|g
  · exact (one j w g a).later (by omega)
  exact (two j w g a).later (by omega)

theorem language (j : Nat) (w : Word) :
    Halts next target.marked (row j w) ↔ Test j w := by
  constructor
  · intro h
    by_cases d : End j w=0
    · apply Classical.byContradiction
      intro g
      exact stable j w ⟨d,fun x => g (.inl x),fun x => g (.inr (.inl x))⟩ h
    right;right
    exact ⟨d,Classical.byContradiction (fun u => noOne j w u h)⟩
  intro h
  obtain ⟨i,_,m⟩ := byBound j w h
  exact ⟨i,m⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade
