import Rule30.CopperCarillonListen

/-! The same station interprets individual head observations or the accepted command intervals modulo seven. It is sufficient to retain highs in three phases. -/
namespace Rule30.Copper.Carillon
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Track.Latch (Emitter read Alarm)

set_option Elab.async false

def Feeds (P v : Word) (s : Stream) :=
  (∀j,s j=true → Track.High (Track.Latch.initial P v) j) ∧
  (∀j,Track.High (Track.Latch.initial P v) j →
    (j%8=0 ∨ j%8=2 ∨ j%8=4) → s j=true)

def interval (f : Nat → Nat) : Stream := fun j =>
  let g := TrackClock.gap f j % 7
  decide (g=0 ∨ g=1 ∨ g=2 ∨ g=4)

variable {P v : Word} {s : Stream} {H : Prop}

theorem heads (P v : Word) (retry : Nat → Nat) : Feeds P v (read P v retry) :=
  ⟨fun j => (Track.Latch.physical P v retry j).mp,
    fun j h _ => (Track.Latch.physical P v retry j).mpr h⟩

theorem gaps (h : Emitter P v H) (launch : Bool) :
    Feeds P v (interval (Track.Latch.Clock.trace P v launch)) := by
  constructor
  · intro j a
    apply Track.Latch.Clock.high (launch:=launch) h
    unfold TrackClock.accepts
    exact of_decide_eq_true a
  exact fun j b q => decide_eq_true (Track.Latch.Clock.permitted h launch j b q)

def sound (P v : Word) (s : Stream) := ∀j,s j=true → Track.High (Track.Latch.initial P v) j

theorem authentic (h : Emitter P v H) (a : sound P v s) (e : Row) {t : Nat}
    (p : listen (start s e) t) : H := by
  obtain ⟨j,⟨_,⟨u,w,r⟩,_⟩,_⟩ := (exact _ _ _).mp p
  exact h.explicit.mp ⟨j,a _ u,a _ w,a _ r⟩

def Locked (P v : Word) (j : Nat) :=
  iterateSource CTS.next (Track.Latch.initial P v) j=Track.Latch.seed P

theorem lock (h : Emitter P v H) (e : H) : ∃j,Locked P v j := by
  obtain ⟨j,w⟩ := h.stable e
  exact ⟨j,(w 0).1⟩

theorem shift {j : Nat} (h : Locked P v j) (n : Nat) : Locked P v (j+40*n) := by
  unfold Locked at *
  rw [Code.plus,h,Track.Latch.cycle]

theorem grouped (h : Emitter P v H) {j : Nat} (l : Locked P v j) : j%8=0 := by
  rw [←Track.Latch.Clock.phase h j,l]
  rfl

theorem opening {j : Nat} (l : Locked P v j) (i : Nat) :
    Track.High (Track.Latch.initial P v) (j+i) ↔ Peal.slots i := by
  rw [Track.High,Code.plus,l]
  exact Track.Latch.high_iff _ _

theorem valid (h : Emitter P v H) (a : Feeds P v s) {j : Nat} (l : Locked P v j) :
    hit s j := by
  have r := grouped h l
  have g (i : Nat) (w : Peal.slots i) (q : i=0 ∨ i=10 ∨ i=20) : s (j+i)=true :=
    a.2 _ ((opening l i).mpr w) (by omega)
  have b (i : Nat) (f : ¬Peal.slots i) : s (j+i)=false :=
    Bool.eq_false_iff.mpr fun e => f ((opening l i).mp (a.1 _ e))
  exact ⟨r,⟨g 0 (by decide) (by decide),g _ (by decide) (by decide),g _ (by decide) (by decide)⟩,
    b _ (by decide),b _ (by decide)⟩

theorem precise (h : Emitter P v H) (a : Feeds P v s) {j : Nat} (l : Locked P v j) (i : Nat) :
    hit s (j+i) ↔ i%40=0 := by
  constructor
  · rintro ⟨_,⟨u,w,q⟩,_⟩
    have b : Track.Triple (Track.Latch.initial P v) (j+i) := ⟨a.1 _ u,a.1 _ w,a.1 _ q⟩
    have c := Track.Triple.later l (Nat.le_add_right _ _) b
    rw [Nat.add_sub_cancel_left,Track.Latch.triple_iff] at c
    exact c
  intro f
  obtain ⟨n,rfl⟩ := Nat.dvd_of_mod_eq_zero f
  exact valid h a (shift l n)

end Rule30.Copper.Carillon
