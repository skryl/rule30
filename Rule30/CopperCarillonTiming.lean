import Rule30.CopperCarillonSignal

/-! Exact 530,800-tick recurrence after the latch stabilizes. The full-trace row is conditional on supply. Its western field need not be periodic on arbitrary input streams. -/
namespace Rule30.Copper.Carillon
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Track.Latch (Emitter read Alarm)

set_option Elab.async false

theorem clock (j : Nat) : date j=13270*j+266503 := by
  unfold date moment period;omega

def Cadence (x : Row) (j : Nat) :=
  ∀t,date j≤t → (listen x t ↔ ∃n,t=date j+530800*n)

variable {P v : Word} {s : Stream} {H : Prop}

theorem settled (h : Emitter P v H) (a : Feeds P v s) {j : Nat} (l : Locked P v j) (e : Row) :
    Cadence (start s e) j := by
  intro t r
  rw [exact]
  constructor
  · rintro ⟨k,w,rfl⟩
    rw [clock,clock] at r
    have u := (precise h a l (k-j)).mp (by rw [Nat.add_sub_of_le (by omega)];exact w)
    exact ⟨(k-j)/40,by rw [clock,clock];omega⟩
  rintro ⟨n,rfl⟩
  exact ⟨j+40*n,(precise h a l _).mpr (by omega),by rw [clock,clock];omega⟩

theorem recurring (h : Emitter P v H) (a : Feeds P v s) (e : Row) :
    (∃j,Cadence (start s e) j) ↔ H := by
  constructor
  · rintro ⟨j,f⟩
    exact authentic h a.1 e ((f (date j) (Nat.le_refl _)).mpr ⟨0,rfl⟩)
  intro x
  obtain ⟨j,b⟩ := lock h x
  exact ⟨j,settled h a b e⟩

def Exterior (s : Stream) :=
  ∃u r : Nat,0<r ∧ ∀e,∀i≤(-1:Int)-u,start s e (i-r)=start s e i

theorem periodic {k : Nat} (f : ∀j,k≤j → s (j+40)=s j) : Exterior s := by
  have c : Cyclic (program s) k 40 := by
    refine ⟨by decide,fun j b => ?_⟩
    rw [program,program,f _ b,act,act,show (j+40)%8=j%8 by omega]
  obtain ⟨u,r,b,z⟩ := c.west
  exact ⟨u,r,b,fun e => z initial e⟩

theorem permanent (h : Emitter P v H) (g : H) :
    ∀ retry,Exterior (read P v retry) := by
  obtain ⟨j,w⟩ := h.arrival.mpr g
  intro r
  apply periodic (k:=j)
  intro i z
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le z
  apply Bool.eq_iff_iff.mpr
  rw [Nat.add_assoc,(w r _).1,(w r _).1,show (n+40)%40=n%40 by omega]

theorem fixed {n : Nat} (p : Fin n → Two.Instr (Fin n)) (x : Two.Config (Fin n))
    (e : Row) (retry : Nat → Nat) (launch : Bool) :
    let w := Track.Latch.Fixed.word p x
    let z := Track.Latch.Fixed.P
    let g := Halts (Two.step p) (Two.stopped p) x
    ((∃j,Cadence (start (read z w retry) e) j) ↔ g) ∧
      ((∃j,Cadence (start (interval (Track.Latch.Clock.trace z w launch)) e) j) ↔ g) :=
  let h := Track.Latch.Fixed.correct p x
  ⟨recurring h (heads _ _ _) e,recurring h (gaps h launch) e⟩

end Rule30.Copper.Carillon
