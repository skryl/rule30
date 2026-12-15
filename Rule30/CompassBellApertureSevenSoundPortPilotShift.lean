import Rule30.CompassBellApertureSevenSoundPortPilotTwins

/-! The extra zero consumes one more phase but cannot append.
A whole nonempty generation is then consumed in the wrong phases. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot.Twins
open Compass.Pulse (Word)

theorem ordinary (k m : Nat) (a : k=0 ∨ k=6) :
    ∃j r,(j=0 ∨ j=6) ∧ Reads k (units m) j (units r) := by
  induction m generalizing k with
  | zero => exact ⟨k,0,a,⟨by rcases a with rfl|rfl <;> rfl,rfl⟩⟩
  | succ m ih =>
    rcases a with rfl|rfl
    · obtain ⟨j,r,h,g⟩ := ih 6 (Or.inr rfl)
      exact ⟨j,r,h,first.join g⟩
    obtain ⟨j,r,h,g⟩ := ih 0 (Or.inl rfl)
    exact ⟨j,r+1,h,second.join g⟩

theorem shifted (m n : Nat) :
    ∃j a b,j%2=1 ∧ Reads 6 (extra m n) j (bar a b) := by
  obtain ⟨i,a,h,g⟩ := ordinary 6 m (Or.inr rfl)
  obtain ⟨k,v,w⟩ : ∃k,(k=0 ∨ k=6) ∧ Reads i gap k gap := by
    rcases h with rfl|rfl
    · exact ⟨_,Or.inr rfl,sepLeft⟩
    exact ⟨_,Or.inl rfl,sepRight⟩
  obtain ⟨r,b,l,f⟩ := ordinary k n v
  obtain ⟨j,p,q⟩ : ∃j,j%2=1 ∧ Reads r [false] j [] := by
    rcases l with rfl|rfl
    · exact ⟨1,rfl,rfl,rfl⟩
    exact ⟨7,rfl,rfl,rfl⟩
  have u := (((g.join w).join f).join q)
  rw [List.append_nil] at u
  exact ⟨j,a,b,p,u⟩

theorem odd (k : Nat) (h : k%2=1) : production program (3*k) true=[] := by
  have q : (phase program (3*k)).val%2=1 := by
    change (3*k/3%12)%2=1
    omega
  unfold production
  rw [if_pos rfl]
  generalize phase program (3*k)=i at *
  exact (show ∀i : Fin program.size,i.val%2=1 → program.rules i=[] by decide +kernel) i q

theorem beadOff (k : Nat) (h : k%2=1) : emit k bead=[] := by
  rw [bead,transfer,odd k h]
  rfl

theorem gapOff (k : Nat) (h : k%2=1) : emit k gap=[] := by
  rw [gap,transfer,transfer,transfer,odd _ (by omega)]
  rfl

theorem unitsOff (k m : Nat) (h : k%2=1) : emit k (units m)=[] := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [units,joined,beadOff k h,ih _ (by rw [show bead.length=6 from rfl];omega)]
    rfl

theorem exhausted (k m n : Nat) (h : k%2=1) : emit k (bar m n)=[] := by
  rw [bar,joined,joined,unitsOff k m h,gapOff _ (by rw [length];omega),
    unitsOff _ _ (by rw [List.length_append,length,show gap.length=6 from rfl];omega)]
  rfl

theorem remains (m n : Nat) : bar m n≠[] := by simp [bar,gap]

abbrev State := Nat × Word
def step (s : State) : State := ((s.1+s.2.length)%12,emit s.1 s.2)
def runFrom (s : State) := iterateSource step s
def atDepth (m n d : Nat) := runFrom (0,tape m n) d

theorem Reads.stepEq {i j : Nat} {u v : Word} (a : Reads i u j v) :
    step (i,u)=(j,v) := Prod.ext a.target a.writes

theorem advance {i j : Nat} {u v : Word} (a : Reads i u j v) (d : Nat) :
    runFrom (i,u) (d+1)=runFrom (j,v) d := by
  rw [runFrom,iterateSource,a.stepEq]
  rfl

theorem forever (i d : Nat) : (runFrom (i,[]) d).2=[] := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => exact ih ((i+0)%12)

theorem apart (m n d : Nat) (h : m%2≠n%2) : (atDepth m n (d+3)).2=[] := by
  obtain ⟨r,g⟩ := different m n h
  obtain ⟨j,a,b,l,q⟩ := shifted (m/2) r
  rw [atDepth,advance g,advance q]
  have e : step (j,bar a b)=((j+(bar a b).length)%12,[]) := Prod.ext rfl (exhausted j a b l)
  rw [runFrom,iterateSource,e]
  exact forever _ _

theorem waiting (m n : Nat) : (atDepth m n 2).2≠[] := by
  by_cases h : m%2=n%2
  · rw [atDepth,advance (equal _ _ h)]
    by_cases a : m/2%2=n/2%2
    · rw [advance (equal _ _ a)]
      exact pending _ _
    obtain ⟨r,g⟩ := different _ _ a
    rw [advance g]
    exact notEmpty _ _
  obtain ⟨r,g⟩ := different m n h
  obtain ⟨j,a,b,l,q⟩ := shifted (m/2) r
  rw [atDepth,advance g,advance q]
  exact remains _ _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot.Twins
