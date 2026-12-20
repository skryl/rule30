import Rule30.TrackSpoolQuotientFieldForkVisit
import Rule30.TrackSpoolQuotientTapRun
import Rule30.LampStopOctaveAlarm

/-!
A two-input instruction with a raw, causally effective answer. The four
branches feed a fixed-width compiler. A subsequent bit tap emits the
answer and makes it the control input of the next instruction. Changing
that one bit reverses the next control input, with exactly the same
remaining tape and clock.
-/
namespace Rule30.TrackSpool.Quotient.Field.Fork
open LampStop.Octave

abbrev Table := Bool → Bool → Bool
def choose (g : Table) (i : Fin 8) :=
  Tap.start (g (decide (2≤i.val)) (decide (i.val%2=0)))

theorem selected (g : Table) (q b : Bool) : choose g (pair q b)=Tap.start (g q b) := by
  cases q <;> cases b <;> rfl

def code : List Op := [.s01,.s12,.s23]
def back (j : Int) (w : Row) :=
  tape j code (placePart .ab (j-3672) w)
def write (j : Int) (w : Row) :=
  LampStop.Octave.block .s34 j (back (j-1224) w)
def stage (j : Int) (g : Table) (w : Row) :=
  tape (j-315) (compile (choose g)) (write (j-147195) w)
def gate (j : Int) (g : Table) (b : Bool) (w : Row) :=
  supply j b (stage j g w)

def Waiting (z : Row) (j : Int) (q : Bool) (w : Row) :=
  Edge z j .b (incoming q) ∧ ∀r,r<j → z r=w r
def Armed (z : Row) (j : Int) (q : Bool) (w : Row) :=
  Edge z j .a (Tap.start q) ∧ ∀r,r<j → z r=write j w r

variable {z w : Row} {j : Int} {q b : Bool} {g : Table}

theorem guide (h : Edge z j .a (Tap.start q)) (a : ∀r,r<j → z r=back j w r) :
    Waiting (run z 11553) (j-3969) q w := by
  unfold back at a
  obtain ⟨c,d⟩ := flow h a
  have e : execute code (Tap.start q)=incoming q := by cases q <;> decide
  rw [e] at c
  obtain ⟨u,v⟩ := pass (a:=.ab) c d
  rw [←run_add,show Part.ab.port (j-1224*↑code.length)=j-3969 by
    rw [Part.port,show Part.ab.cost=897 by rfl,show code.length=3 by rfl];omega] at u v
  exact ⟨u,v⟩

theorem read (h : Waiting z j q (gate j g b w)) :
    z j=q ∧ z (j-19)=b ∧ Armed (run z 427119) (j-147195) (g q b) w := by
  have a : Ready z j q b (stage j g w) := h
  obtain ⟨c,d⟩ := receive a
  unfold stage at d
  obtain ⟨u,v⟩ := transform (choose g) c d
  rw [←run_add,show j-315-146880=j-147195 by omega] at u v
  rw [selected] at u
  exact ⟨(operands a).1,(operands a).2,u,v⟩

theorem signal (h : Armed z j q w) : run z 63 (j-4)=q := by
  have m := Tap.shows (b:=true) (w:=back (j-1224) w) h.1 h.2
  rw [m]
  cases q <;> decide

theorem forward (h : Armed z j q w) :
    Waiting (run z 15105) (j-5193) q w := by
  have a := h.2
  unfold write at a
  obtain ⟨u,v⟩ := LampStop.Octave.step h.1 a
  rw [(by decide : ∀q, Op.s34.apply (Tap.start q)=Tap.start q) q] at u
  have d := guide u v
  rw [←run_add,show j-1224-3969=j-5193 by omega] at d
  exact d

theorem reverse (h : Armed z j q w) :
    Waiting (run (Tap.changed z j) 15042) (j-5193) (!q) w := by
  have a := h.2
  unfold write at a
  obtain ⟨u,v⟩ := Tap.exchange h.1 a
  have d := guide (q:=!q) u v
  rw [←run_add,show j-1224-3969=j-5193 by omega] at d
  exact d

def period := 442224
def drift : Int := 152388
def emit := 427182
def point (j : Int) := j-147199

theorem action (h : Waiting z j q (gate j g b w)) :
    z j=q ∧ z (j-19)=b ∧ run z emit (point j)=g (z j) (z (j-19)) ∧
    Waiting (run z period) (j-drift) (g q b) w := by
  obtain ⟨c,d,a⟩ := read h
  have f := forward a
  have e := signal a
  rw [←run_add,show j-147195-5193=j-drift by unfold drift;omega] at f
  rw [←run_add,show j-147195-4=point j by unfold point;omega] at e
  exact ⟨c,d,by rw [c,d];exact e,f⟩

def trial (z : Row) (j : Int) :=
  HiddenTile.Relay.put (run z emit) (point j) (!run z emit (point j))

theorem cause (h : Waiting z j q (gate j g b w)) :
    (∀k,trial z j k≠run z emit k ↔ k=point j) ∧
    Waiting (run (trial z j) 15042) (j-drift) (!(g q b)) w := by
  constructor
  · intro k
    rw [trial,HiddenTile.Relay.put]
    by_cases e : k=point j
    · simp [e]
    simp [e]
  have f := reverse (read h).2.2
  rw [Tap.changed,←run_add,show j-147195-5193=j-drift by unfold drift;omega,
    show j-147195-4=point j by unfold point;omega] at f
  exact f

end Rule30.TrackSpool.Quotient.Field.Fork
