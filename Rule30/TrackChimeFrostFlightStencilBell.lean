import Rule30.TrackChimeFrostFlightStencilTwins

/-! Only one raw bit is observed at each selected attempt.
If the encoded counter machine halts, the same station has
arbitrarily late retries. No assertion about unselected bits. -/
namespace Rule30.TrackChime.Frost.Flight.Stencil
open HiddenTile.Ivy.Fifo (Word)
open Online (At)
set_option Elab.async false
set_option maxHeartbeats 500000

open HiddenTile.Ivy.Fifo (line)
def Pick (P : CTS.Program) (x : Row) (k t : Nat) (a : Int) :=
  ∃i q n,Online.State P x i q n ∧ t=instant i n k ∧ a=receiver i t+1

def Bell (P : CTS.Program) (x : Row) (k t : Nat) (a : Int) :=
  Pick P x k t a ∧ run x t a=true

variable {P : CTS.Program} {w : Word} {i n : Nat}

theorem toBell {q : Online.Mark} (g : Online.State P (seed w) i q n)
    (e : line P w i=[]) (k : Nat) :
    Bell P (seed w) k (instant i n k) (receiver i (instant i n k)+1) := by
  obtain ⟨rfl,rfl⟩ := Online.sound _ _ _ _ _ g
  exact ⟨⟨i,_,_,g,rfl,rfl⟩,(singleCell (Online.atStart P w i) k).mpr e⟩

theorem bellAt {k t : Nat} {a : Int} (e : Bell P (seed w) k t a) :
    ∃i,Online.Good P w i ∧ line P w i=[] ∧
      t=instant i (Online.start P w i) k ∧ a=receiver i t+1 := by
  rcases e with ⟨⟨i,q,n,s,rfl,rfl⟩,h⟩
  obtain ⟨rfl,rfl⟩ := Online.sound _ _ _ _ _ s
  exact ⟨i,s,(singleCell (Online.atStart P w i) k).mp h,rfl,rfl⟩

theorem once {k t u : Nat} {a b : Int} (e : Bell P (seed w) k t a)
    (v : Bell P (seed w) k u b) : t=u ∧ a=b := by
  obtain ⟨i,g,h,rfl,rfl⟩ := bellAt e
  obtain ⟨j,s,z,rfl,rfl⟩ := bellAt v
  by_cases y : i<j
  · exact (Online.live _ _ _ s _ y h).elim
  by_cases y : j<i
  · exact (Online.live _ _ _ g _ y z).elim
  rw [show i=j by omega]
  exact ⟨rfl,rfl⟩

theorem occurs (P : CTS.Program) (w : Word) (k : Nat) :
    (∃t a,Bell P (seed w) k t a) ↔ Halts CTS.next CTS.halted (CTS.initial P w) := by
  constructor
  · rintro ⟨t,a,h⟩
    obtain ⟨i,g,e,_⟩ := bellAt h
    exact ⟨i,e⟩
  intro l
  obtain ⟨c,v⟩ := (Online.correct P w).mpr l
  obtain ⟨i,s,y,_⟩ := Online.provenance _ _ _ v
  exact ⟨_,_,toBell s y k⟩

variable {r : Nat} (p : Fin r → Two.Instr (Fin r)) (s : Two.Config (Fin r))

theorem physicalBit (k : Nat) :
    (∃t a,Bell Penta.Fixed.source (seed (Penta.Fixed.input p s)) k t a) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (occurs _ _ k).trans (Penta.Fixed.correct p s)

theorem late (n : Nat) :
    (∃k t a,n<t ∧ Bell Penta.Fixed.source (seed (Penta.Fixed.input p s)) k t a) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨k,t,a,_,g⟩
    exact (physicalBit p s k).mp ⟨t,a,g⟩
  intro h
  obtain ⟨t,a,b⟩ := (physicalBit p s (n+1)).mpr h
  obtain ⟨i,g,e,v,_⟩ := bellAt b
  refine ⟨_,_,_,?_,b⟩
  have z : 0<unitAt i := Nat.two_pow_pos _
  have := Nat.le_mul_of_pos_left (n+1) (show 0<4*unitAt i by omega)
  rw [v,instant];omega

end Rule30.TrackChime.Frost.Flight.Stencil
