import Rule30.DrumEastLampReaderClock

/-! A time-independent local output test and a single-site periodic
benchmark. The direct archive reader taps the generated XOR on its
outgoing ray and cancels the polarity in the simultaneous marker. -/
namespace Rule30.DrumEast.Lamp.Stream.Reader
open Roll (atSame)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def answer (z : Row) (m : Mode) (f : Bool) : Bool := match m with
  | .copy => xor (z 46) f
  | .front => xor (z 86) (z 76 && xor (z 46) f)
  | .rear => xor (z 57) f

def pulse (z : Row) (m : Mode) := sees z m false || sees z m true

def hit (z : Row) (m : Mode) :=
  (sees z m false && answer z m false) || (sees z m true && answer z m true)

/-- A mode pulse together with one unchanged cell of the current row. -/
def readBit (z : Row) (m : Mode) (i : Int) := pulse z m && z i

theorem fired (z : Row) (m : Mode) :
    pulse z m=true ↔ ∃f,sees z m f=true := by
  rw [pulse,Bool.or_eq_true]
  constructor
  · exact fun h => h.elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩)
  rintro ⟨f,h⟩
  cases f
  · exact Or.inl h
  exact Or.inr h

theorem positive (z : Row) (m : Mode) :
    hit z m=true ↔ ∃f,sees z m f=true ∧ answer z m f=true := by
  rw [hit,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · exact fun h => h.elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩)
  rintro ⟨f,h⟩
  cases f
  · exact Or.inl h
  exact Or.inr h

variable (p : Program) (a b : Bool) (tail : Row) (j : Nat)

theorem result {m : Mode} {c f : Bool} (h : (p j).1=feed m c f) :
    answer (view (row p a b tail) (date p j)) m f=(state p a b (j+1)).2 := by
  obtain ⟨_,d,w,y,x⟩ := picture p a b tail j h
  rw [state,h]
  dsimp only
  cases m <;> simp only [answer,d,w,y,x,feed,effect]
  exact (show ∀u v t : Bool,xor (xor u v) t=xor (xor u t) v by decide) _ _ _

theorem pulses (t : Nat) (m : Mode) :
    pulse (view (row p a b tail) t) m=true ↔
      ∃j,t=date p j ∧ ∃c f,(p j).1=feed m c f := by
  rw [fired]
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨i,d,c,e⟩ := (classify ..).mp h
    exact ⟨i,d,c,f,e⟩
  rintro ⟨i,d,c,f,e⟩
  exact ⟨f,(classify ..).mpr ⟨i,d,c,e⟩⟩

/-- One test for every tick, with no schedule as an input. It never
fires between commands, in a wait, or on a plain binary operation. -/
theorem hits (t : Nat) (m : Mode) :
    hit (view (row p a b tail) t) m=true ↔
      ∃j,t=date p j ∧ (∃c f,(p j).1=feed m c f) ∧ (state p a b (j+1)).2=true := by
  rw [positive]
  constructor
  · rintro ⟨f,h,y⟩
    obtain ⟨i,rfl,c,e⟩ := (classify ..).mp h
    rw [result p a b tail i e] at y
    exact ⟨i,rfl,⟨c,f,e⟩,y⟩
  rintro ⟨i,rfl,⟨c,f,e⟩,y⟩
  exact ⟨f,(classify ..).mpr ⟨i,rfl,c,e⟩,(result p a b tail i e).trans y⟩

theorem raw (t : Nat) (m : Mode) :
    readBit (view (row p a b tail) t) m 76=true ↔
      ∃j,t=date p j ∧ (∃c f,(p j).1=feed m c f) ∧ (state p a b j).2=true := by
  rw [readBit,Bool.and_eq_true,pulses]
  constructor
  · rintro ⟨⟨i,rfl,c,f,e⟩,y⟩
    rw [(picture p a b tail i e).2.2.2.1] at y
    exact ⟨i,rfl,⟨c,f,e⟩,y⟩
  rintro ⟨i,rfl,⟨c,f,e⟩,y⟩
  exact ⟨⟨i,rfl,c,f,e⟩,((picture p a b tail i e).2.2.2.1).trans y⟩

def Regular (p : Program) := ∀j,(p j).2=0

theorem pace (h : Regular p) : phase p j=75+220*j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [phase,ih,h];omega

theorem dates (h : Regular p) : date p j=7247+8580*j := by
  rw [date,pace p j h]
  omega

/-- A single literal cell for every operation, including the binary
gates, at a fixed phase of a constant sampling period. -/
theorem single (h : Regular p) :
    view (row p a b tail) (10452+8580*j) 517=(state p a b (j+1)).2 := by
  have e := (feedback p a b tail j).1
  rw [lamp,cell,pace p j h] at e
  rw [view,path,state]
  exact (atSame (by omega) (by omega)).trans e

def zero (_ : Nat) := 0

variable (s : Nat → Bool)

theorem archiveInput :
    row (Archive.program s zero) a b tail (-10546-12540*(j:Int))=s j := by
  have h := Archive.literal s zero a b tail j
  rw [siteOf,← programDates s zero .rear,pace _ _ (fun _ => rfl)] at h
  exact Eq.trans (congrArg _ (by omega)) h

/-- Unbounded literal streams, both free eastern bits, and arbitrary
eastern exterior. The site at offset 57 is on the input's +1 ray. -/
theorem archiveRay :
    let p := Archive.program s zero
    let z := view (row p a b tail) (7247+8580*j)
    let f := Archive.correction s zero j
    sees z .rear f=true ∧ xor (z 46) f=s j ∧ xor (z 57) f=Archive.value s zero a b j ∧
      z 76=(state p a b j).2 ∧ z 86=(state p a b j).1 ∧
      path (7247+8580*j)+57=(-10546-12540*(j:Int))+(7247+8580*(j:Int)) := by
  let p := Archive.program s zero
  have e := Archive.action s zero j
  have r := result p a b tail j e
  obtain ⟨h,c,_,u,v⟩ := picture p a b tail j e
  rw [Archive.transition] at r
  dsimp only
  rw [← dates p j (fun _ => rfl)]
  refine ⟨h,?_,r,u,v,?_⟩
  · rw [c]
    exact (show ∀x y : Bool,xor (xor x y) y=x by decide) _ _
  rw [dates p j (fun _ => rfl),path]
  omega

theorem archiveHits (t : Nat) :
    hit (view (row (Archive.program s zero) a b tail) t) .rear=true ↔
      ∃j,t=7247+8580*j ∧ Archive.value s zero a b j=true := by
  rw [hits]
  constructor
  · rintro ⟨i,d,_,e⟩
    rw [dates _ _ (fun _ => rfl)] at d
    rw [Archive.transition] at e
    exact ⟨i,d,e⟩
  rintro ⟨i,d,e⟩
  refine ⟨i,d.trans (dates _ _ (fun _ => rfl)).symm,
    ⟨_,_,Archive.action s zero i⟩,?_⟩
  rw [Archive.transition]
  exact e

theorem archiveSingle :
    view (row (Archive.program s zero) a b tail) (10452+8580*j) 517=
      Archive.value s zero a b j := by
  rw [single _ _ _ _ _ (fun _ => rfl),Archive.transition]

end Rule30.DrumEast.Lamp.Stream.Reader
