import Rule30.PentaTollEastStrikeGridFifoCadenceDropLate

/-! Locate the active station purely from physical changes. Seven
slots apart, the entire negative side of the unshifted station agrees.
The first eight packet cells must change somewhere. A single observed
difference gives a finite bound on how far west to search. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1400

theorem raw (y : Row) (t : Nat) : trace y t=run y t (site t) := by
  rw [trace,Needle.sample,move,Ruler.frame,site]
  congr 1
  omega

def early (cut : Nat) := 524288*(2*cut.log2+2)
def laterSlot (cut : Nat) := 524288*(2*cut.log2+9)
def location (n i : Nat) := (i:Int)-↑(8*n:Nat)
def bound (cut n : Nat) := laterSlot cut+8*n

def Change (y : Row) (cut n : Nat) :=
  ∃i : Nat,i<8 ∧ run y (early cut) (location n i)≠run y (laterSlot cut) (location n i)

def Last (y : Row) (cut n : Nat) :=
  Change y cut n ∧ ∀m,n<m → m≤bound cut n → ¬Change y cut m

/-- The binary point in the western controller is placed eight times
d cells west. At least half of this displacement remains blank on
the east. No exact length or marker is part of the observer's input. -/
structure Placed (y : Row) (d : Nat) : Prop where
  station : ∃x, initial gate x ∧ y=Glide.translated x (8*d)
  quiet : ∀i : Int,-↑(4*d:Nat)<i → y i=false

theorem held {x : Row} (g : initial gate x) (cut : Nat) (i : Int) (u : i<0) :
    run x (early cut) i=run x (laterSlot cut) i := by
  let m := 2*cut.log2+2
  have q : Controller.Repeats gate m 7 :=
    ⟨by decide,fun j _ => fixed.2 j (by omega)⟩
  have e := (runs g (m+7)).base i u
  rw [supply,controller.shared q] at e
  exact ((runs g m).base i u).trans e.symm

variable {y : Row} {d : Nat} (g : Placed y d)
include g

theorem clear : ∀i : Int,0<i → y i=false := fun i l => g.quiet i (by omega)

theorem live (cut : Nat) : Change y cut d := by
  obtain ⟨x,a,rfl⟩ := g.station
  obtain ⟨i,l,u,e⟩ := changes a (2*cut.log2+2) (2*cut.log2+9) (by omega) (by omega)
  refine ⟨i.toNat,by omega,?_⟩
  rw [Glide.moved,Glide.moved,location,Int.sub_add_cancel,Int.toNat_of_nonneg l]
  exact e

theorem earlier (cut n : Nat) (h : Change y cut n) : n≤d := by
  obtain ⟨x,a,rfl⟩ := g.station
  obtain ⟨i,l,e⟩ := h
  rw [Glide.moved,Glide.moved] at e
  apply Classical.byContradiction
  intro b
  exact e (held a _ _ (by unfold location;omega))

theorem within (cut n : Nat) (h : Change y cut n) : d≤bound cut n := by
  obtain ⟨i,l,e⟩ := h
  apply Classical.byContradiction
  intro b
  have q : early cut≤laterSlot cut := by unfold early laterSlot;omega
  have f (t : Nat) (u : t≤laterSlot cut) : run y t (location n i)=false := by
    have r := Cascade.ahead y (-↑(4*d:Nat)) g.quiet t
      (-↑(4*d:Nat)+(t:Int)-location n i) (by unfold bound at b;unfold location;omega)
    rwa [Cascade.frame,show -↑(4*d:Nat)+(t:Int)-(-↑(4*d:Nat)+↑t-location n i)=location n i
      by omega] at r
  exact e ((f _ q).trans (f _ (Nat.le_refl _)).symm)

theorem unique (cut n : Nat) : Last y cut n ↔ n=d := by
  constructor
  · rintro ⟨b,f⟩
    rcases Nat.eq_or_lt_of_le (earlier g cut n b) with h|h
    · exact h
    exact False.elim (f _ h (within g cut n b) (live g cut))
  rintro rfl
  exact ⟨live g cut,fun m l _ h => Nat.not_lt_of_ge (earlier g cut m h) l⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
