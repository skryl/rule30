import Rule30.CompassQueueFlareLateClock

/-! Classification of the two-phase program. All generated bits
are ones. An input containing any one marks the second phase
by the second step of the new generation at latest. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
open Pulse (Word)
open CTS (Config initial next)
open Focus.Path (state)

def row (j : Nat) (w : Word) : Config program := ⟨⟨j%2,by change j%2<2;omega⟩,w⟩
def picked (j : Nat) (b : Bool) : Word := if b && j%2==0 then [true] else []
def Win (j : Nat) (w : Word) (n : Nat) :=
  ∃ i≤n,target.marked (iterateSource next (row j w) i)

theorem nextRow (j : Nat) (b : Bool) (w : Word) :
    next (row j (b::w))=row (j+1) (w++picked j b) := by
  cases b <;> simp [next,row,picked,program]

theorem hit (j : Nat) (w : Word) (h : j%2=1) :
    target.marked (row j (true::w)) := ⟨Fin.ext h,rfl⟩

theorem runOff (j : Nat) (w : Word) (h : true∉w) :
    ¬Halts next target.marked (row j w) := by
  induction w generalizing j with
  | nil => exact fun ⟨i,g⟩ => Queue.silent (p:=target) (c:=row j []) rfl i g
  | cons b w ih =>
    cases b
    · rintro ⟨i,g⟩
      cases i
      · exact Bool.false_ne_true (Option.some.inj g.2)
      rw [iterateSource,nextRow,show picked j false=[] from rfl,List.append_nil] at g
      exact ih _ (by simpa using h) ⟨_,g⟩
    exact False.elim (h (by simp))

def bound (n : Nat) := n+(1-n%2)

theorem consume (j : Nat) (v z : Word) (a : true∈v++z) (b : ∀ x∈z,x=true) :
    Win j (v++z) (v.length+(1-(j+v.length)%2)) := by
  induction v generalizing j z with
  | nil =>
    cases z with
    | nil => simp at a
    | cons x z =>
      obtain rfl := b x (by simp)
      by_cases e : j%2=1
      · exact ⟨0,Nat.zero_le _,hit _ _ e⟩
      refine ⟨1,by simp;omega,?_⟩
      rw [List.nil_append,iterateSource,iterateSource,nextRow,
        show picked j true=[true] by simp [picked,show j%2=0 by omega]]
      cases z with
      | nil => exact hit (j+1) [] (by omega)
      | cons y z =>
        obtain rfl := b y (by simp)
        exact hit (j+1) (z++[true]) (by omega)
  | cons x v ih =>
    rw [List.cons_append,List.length_cons]
    by_cases d : x=true ∧ j%2=1
    · rw [d.1]
      exact ⟨0,Nat.zero_le _,hit _ _ d.2⟩
    have t : true∈v++(z++picked j x) := by
      cases x
      · simpa [picked] using a
      have e : j%2=0 := by simp at d;omega
      simp [picked,e]
    have u : ∀ y∈z++picked j x,y=true := by
      intro y l
      rw [List.mem_append] at l
      apply l.elim (b _)
      unfold picked
      split <;> simp
    obtain ⟨i,h,m⟩ := ih (j+1) _ t u
    exact ⟨i+1,by omega,by rw [iterateSource,nextRow,List.append_assoc];exact m⟩

theorem byBound (w : Word) (h : true∈w) :
    ∃ i≤bound w.length,target.marked (state program w i) := by
  have p := consume 0 w [] (by simpa using h) (by simp)
  rw [List.append_nil,Nat.zero_add] at p
  exact p

theorem language (w : Word) :
    Halts next target.marked (initial program w) ↔ true∈w := by
  constructor
  · intro h
    by_cases e : true∈w
    · exact e
    exact False.elim (runOff 0 w e h)
  intro h
  obtain ⟨i,_,m⟩ := byBound w h
  exact ⟨i,m⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
