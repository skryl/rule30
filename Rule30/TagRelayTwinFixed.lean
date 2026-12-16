import Rule30.TagRelayTwinPlateEdit

/-! A single pair of genuine exteriors for all four choices, all
gap lengths and every chosen number of additional renewals. -/
namespace Rule30.TagRelay.Veto.Twin.Plate
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home hiding date
open Ivy.Fifo (Word)
open Pins (date)
open Prefix (gapOne gapTwo digitOne digitTwo)
open Rotor.Front.Pair.Compass (bit)

def length (r s q : Nat) := done r s+12+q
def count (q : Nat) (w : Word) := w.length+17+q
def startAt (q : Nat) (w : Word) := Serial.left (date (count q w+1))
def span (q : Nat) (w : Word) := (47-startAt q w).toNat
def template (q : Nat) (w : Word) := board (gapOne w) (gapTwo w) (count q w) (digitOne w) (digitTwo w)
def encoder (q : Nat) := Serial.plate (startAt q) (span q) (template q)

theorem exterior (r s n : Nat) (a b : Bool) (k : Nat) :
    board r s n a b (Serial.left (date (n+1))-1-↑k)=bit (-↑k) := by
  apply Serial.outside
  intro j l
  rw [date,run_add]
  exact Stock.Ready.final (installed _ _ _ _ _) j l

private theorem plate (L : Word → Int) (N : Word → Nat) (z : Word → Row)
    (w : Word) (a : N w=(47-L w).toNat)
    (b : ∀k : Nat,z w (L w-1-↑k)=Rotor.Front.Pair.Compass.bit (-↑k))
    (c : ∀j,47≤j → z w j=false) : (Serial.plate L N z).row w=z w := by
  funext j
  rw [Encoding.row]
  simp only [Serial.plate,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rw [Serial.west.read,←b,show L w-1-↑(L w-j-1).toNat=j by omega]
  split
  · rw [show L w+↑(j-L w).toNat=j by omega]
  rw [c _ (by omega)]
  simp [Serial.east,Period.read]

theorem material (q : Nat) (w : Word) : (encoder q).row w=template q w :=
  plate (startAt q) (span q) (template q) w rfl (exterior _ _ _ _ _) (Pins.blank _ _ _)

theorem size (r s q : Nat) (a b : Bool) : count q (seed r s a b)=length r s q := by
  rw [count,width];rfl

theorem actual (r s q : Nat) (a b : Bool) :
    (encoder q).row (seed r s a b)=board r s (length r s q) a b := by
  obtain ⟨i,j,h,l⟩ := Prefix.parse r s a b
  rw [material,template,i,j,h,l,size]

theorem common (r s q : Nat) (a b c d : Bool) (j : Int) :
    (encoder q).row (seed r s a b) j≠(encoder q).row (seed r s c d) j ↔
      (j=36 ∧ a≠c) ∨ (j=38 ∧ b≠d) := by
  rw [actual,actual];exact Pins.common _ _ _ _ _ _

theorem capacity (r s q : Nat) (a b : Bool) :
    ((encoder q).data (seed r s a b)).length≤11649+709278*(length r s q+1) := by
  rw [encoder,Serial.plate,List.length_ofFn,span,startAt,size]
  unfold Serial.left date anchor period
  omega

theorem Ready.iff {x : Row} {r s q : Nat} {a b : Bool} (g : Ready x r s (length r s q) a b) :
    ((alarm true).eventually x ↔ a=b) ∧ ((alarm false).eventually x ↔ alert a b=true) := by
  constructor
  · constructor
    · rintro ⟨t,f⟩
      obtain ⟨k,_,_,_,e⟩ := (g.both true t).1.mp f
      exact ((exactEmpty r s a b k).mp e).1
    intro h
    refine ⟨date (done r s+11),(g.both true _).1.mpr ⟨_,by unfold length;omega,rfl,
      ⟨by omega,?_⟩,(exactEmpty _ _ _ _ _).mpr ⟨h,?_⟩⟩⟩
    · rw [Nat.add_sub_cancel_left];rfl
    have : timeToEmpty a≤8 := by cases a <;> decide
    omega
  constructor
  · rintro ⟨t,f⟩
    obtain ⟨_,_,_,_,e⟩ := (g.both false t).1.mp f
    exact e
  intro h
  exact ⟨date (done r s),(g.both false _).1.mpr ⟨_,by unfold length;omega,rfl,
    ⟨by omega,by rw [Nat.sub_self];rfl⟩,h⟩⟩

theorem fixed (q : Nat) :
    ∃e : Encoding,e.left=Serial.west ∧ e.right=Serial.east ∧ ∀r s a b,
      let x := e.row (seed r s a b)
      let n := length r s q
      x 36=a ∧ x 38=b ∧
      ((alarm true).eventually x ↔ Halts CTS.next CTS.halted (beginAt r s a b)) ∧
      ((alarm false).eventually x ↔ Halts CTS.next QueueVeto.p.marked (beginAt r s a b)) ∧
      (∀k,k<n → run x (Prefix.event k) 1184=
        Veto.head (Rotor.Front.Pair.Compass.Siren.after (beginAt r s a b) k)) ∧
      (∀u t,((alarm u).fires (run x t) ↔ markAt r s n a b u t) ∧
        (heard u x t ↔ markAt r s n a b u t)) := by
  refine ⟨encoder q,rfl,rfl,?_⟩
  intro r s a b
  rw [actual]
  have g := installed r s (length r s q) a b
  exact ⟨(Pins.literal _ _ _).1,(Pins.literal _ _ _).2,g.iff.1.trans (halts _ _ _ _).symm,
    g.iff.2.trans (source_iff _ _ _ _).symm,fun _ => g.head,g.both⟩

end Rule30.TagRelay.Veto.Twin.Plate
