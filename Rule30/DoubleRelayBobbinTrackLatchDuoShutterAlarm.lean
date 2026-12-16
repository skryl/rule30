import Rule30.DoubleRelayBobbinTrackLatchDuoShutterGate

/-! The same eleven-tick heartbeat runs through installation and
contact. The first missed high occurs exactly on a positive AND. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Shutter
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse renaming word → wrd
set_option Elab.async false

def Aligned (t : Nat) (a : Int) := 32*↑t+153≤a ∧ (38+a+39*↑t)%143=114

def due (t : Nat) (a : Int) := t+2*a.toNat-3

def Verdict (x : Row) (D : Nat) (bit : Bool) :=
    (Column.detects x ↔ bit=true) ∧
    (Column.Heartbeat.intact x ↔ bit=false) ∧
    (∀s,Column.Heartbeat.breaks x s ↔ bit=true ∧ s=D) ∧
    (bit=true → Column.initialPair x (D-1))

variable {x : Row} {t : Nat} {a : Int} {u b : Bool}

theorem Pin.stop (g : Pin x a u b) (l : 153≤a) (q : (114-a)%13=12)
    (no : (u && b)=false) : ¬rings x := by
  have z {y : Row} {i : Nat} (h : Beam.Lock y (a-3) i) (r : i<11) : ¬rings y := by
    rintro ⟨j,v⟩
    have k := (h.keep r j).1
    exact k.quiet (by omega) (by omega) v
  cases u with
  | false => exact z g.blocked (by decide)
  | true =>
    cases b with
    | true => contradiction
    | false =>
      rintro ⟨j,v⟩
      rcases Nat.lt_or_ge j 2 with f|f
      · rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
        · exact g.base.quiet (by omega) (by omega) v
        exact (g.base.next (d:=true) (.inl rfl)).quiet (by change 2≤a-2-1;omega) (by
          change (112+39-1-(a-2-1))%13=12;omega) v
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le f
      exact z g.rejected (by decide) ⟨m,by rw [←run_add];exact v⟩

theorem Pin.go (g : Pin x a true true) (l : 153≤a) (q : (114-a)%13=12) :
    first x (2*a.toNat-2) := by
  let n := ((a-11)/13).toNat
  have k : site n=a-2 := by unfold site n;omega
  have m : Wave (run x 2) (site n) 0 := by rw [k];exact g.sent
  have f := m.signal (Nat.zero_le _)
  rw [show 2*a.toNat-2=2+(flightTime n-0) by unfold flightTime;unfold site at k;omega]
  apply f.shift
  intro i p
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact g.base.quiet (by omega) (by omega)
  exact (g.base.next (d:=true) (.inl rfl)).quiet (by change 2≤a-2-1;omega)
    (by change (112+39-1-(a-2-1))%13=12;omega)

theorem judge {m : Nat} (h : Armed x (site m)) (p : Beam.waiting x t)
    (g : Pin (run x t) a u b) (l : 153≤a) (q : (114-a)%13=12) :
    Verdict x (due t a) (u && b) := by
  have f : rings x ↔ (u && b)=true := by
    constructor
    · rintro ⟨j,v⟩
      by_cases e : j<t
      · exact False.elim (p _ e v)
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
      cases r : u && b
      · exact False.elim (g.stop l q r ⟨_,by rw [←run_add];exact v⟩)
      rfl
    intro y
    obtain ⟨rfl,rfl⟩ := Bool.and_eq_true _ _ |>.mp y
    exact ((g.go l q).shift p).rings
  have e (y : (u && b)=true) : first x (due t a+1) := by
    obtain ⟨rfl,rfl⟩ := Bool.and_eq_true _ _ |>.mp y
    rw [show due t a+1=t+(2*a.toNat-2) by unfold due;omega]
    exact (g.go l q).shift p
  refine ⟨(Column.equivalence h).trans f,?_,?_,?_⟩
  · rw [Column.Heartbeat.exact_clock h,f]
    cases u && b <;> decide
  · intro s
    rw [Column.Heartbeat.first_miss h]
    constructor
    · intro v
      have y := f.mp v.rings
      exact ⟨y,Nat.add_right_cancel (v.unique (e y))⟩
    rintro ⟨y,rfl⟩
    exact e y
  intro y
  rw [Column.time h,show due t a-1+2=due t a+1 by unfold due;omega]
  exact e y

theorem Aligned.exterior (f : Aligned t a) (g : Pin (run x t) a u b)
    {s : Nat} (e : s≤t) : Base (run x s) 13 (51+39*↑s) := by
  have r : Base (run (run x s) (t-s)) (a-2) 112 := by
    rw [←run_add,Nat.add_sub_of_le e]
    exact g.base
  intro i l
  rw [Back.past r i (by unfold Aligned at f;omega)]
  exact same (by unfold Aligned at f;omega)

theorem Aligned.armed (f : Aligned t a) (g : Pin (run x t) a u b) :
    Armed x (site 0) := by
  have y : Base x 13 51 := f.exterior g (Nat.zero_le _)
  rw [show site 0=9 by decide]
  refine ⟨fun i l=>?_,?_⟩
  · rw [y i (by omega),show 47+(i-9)=51+(i-13) by omega]
  rw [wrd,wrd,wrd,wrd,wrd,y _ (by decide),y _ (by decide),y _ (by decide),y _ (by decide)]
  decide

theorem verdict (f : Aligned t a) (g : Pin (run x t) a u b) :
    Verdict x (due t a) (u && b) := by
  have p : Beam.waiting x t :=
    fun _ e => (f.exterior g (Nat.le_of_lt e)).quiet (by decide) (by omega)
  exact judge (f.armed g) p g (by unfold Aligned at f;omega) (by unfold Aligned at f;omega)

theorem restart (f : Aligned t a) (g : Pin x a u b) :
    Verdict x (due 0 a) (u && b) := by
  let d := (8*t)%11
  have k : site d+3<a-2 := by unfold site d;unfold Aligned at f;omega
  have v (i : Int) (l : i<a-2) : x i=bit (47+(i-site d)) := by
    rw [g.base i l]
    exact same (by unfold site d;unfold Aligned at f;omega)
  have h : Armed x (site d) := by
    refine ⟨fun i l=>v i (by omega),?_⟩
    rw [wrd,wrd,wrd,wrd,wrd,v _ (by omega),v _ (by omega),v _ (by omega),v _ (by omega),
      show site d-site d=0 by omega,show site d+1-site d=1 by omega,
      show site d+1+1-site d=2 by omega,show site d+1+1+1-site d=3 by omega]
    decide
  exact judge h (fun _ e=>by omega) g (by unfold Aligned at f;omega) (by unfold Aligned at f;omega)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Shutter
