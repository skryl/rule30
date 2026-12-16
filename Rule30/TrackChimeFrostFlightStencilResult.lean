import Rule30.TrackChimeFrostFlightStencilGeometry

/-! Use the existing external command appointments. At each
appointment the instantaneous ternary test is independent of the
program, tape and station. Off-appointment hits are unrestricted. -/
namespace Rule30.TrackChime.Frost.Flight.Stencil
open HiddenTile.Ivy.Fifo (Word)
open Online (At)
set_option Elab.async false
set_option maxHeartbeats 500000

open HiddenTile.Ivy.Fifo (line)
def Event (P : CTS.Program) (x : Row) (T : Nat) (a : Int) :=
  ∃i q n,Online.State P x i q n ∧ gate x i n=true ∧ T=date i n ∧ a=site i n

variable (P : CTS.Program) (w : Word)

theorem command (i : Nat) :
    reading (seed w) i (Online.start P w i)=(line P w i).head? :=
  correct (Online.atStart ..)

theorem routes (i : Nat) (h : line P w i≠[]) (x y : Nat) (l : x≤2) (r : y≤2) :
    let n := Online.start P w i
    let m := Online.start P w (i+1)
    cone (date i n) (site i n+↑x) (date (i+1) m) (site (i+1) m+↑y) := by
  exact reachable _ _ _ (by have := Online.sequence _ _ _ h;omega) x y l r

theorem provenance (T : Nat) (a : Int) (e : Event P (seed w) T a) :
    ∃i,Online.Good P w i ∧ line P w i=[] ∧
      T=date i (Online.start P w i) ∧ a=site i (Online.start P w i) := by
  obtain ⟨i,q,n,g,v,rfl,rfl⟩ := e
  obtain ⟨rfl,rfl⟩ := Online.sound _ _ _ _ _ g
  have z := (command P w i).symm.trans ((fixed ..).mpr v)
  exact ⟨i,g,by cases e : line P w i <;> simp [e] at z ⊢,rfl,rfl⟩

theorem unique {T s : Nat} {a b : Int}
    (e : Event P (seed w) T a) (h : Event P (seed w) s b) : T=s ∧ a=b := by
  obtain ⟨i,g,u,rfl,rfl⟩ := provenance _ _ _ _ e
  obtain ⟨j,k,v,rfl,rfl⟩ := provenance _ _ _ _ h
  by_cases s : i<j
  · exact (Online.live _ _ _ k _ s u).elim
  by_cases s : j<i
  · exact (Online.live _ _ _ g _ s v).elim
  rw [show i=j by omega]
  exact ⟨rfl,rfl⟩

theorem detector :
    (∃T a,Event P (seed w) T a) ↔ Halts CTS.next CTS.halted (CTS.initial P w) := by
  constructor
  · rintro ⟨T,a,e⟩
    obtain ⟨i,_,u,_⟩ := provenance _ _ _ _ e
    exact ⟨i,u⟩
  intro h
  obtain ⟨c,e⟩ := (Online.correct P w).mpr h
  obtain ⟨i,g,z,_⟩ := Online.provenance _ _ _ e
  have q := Online.atStart P w i
  rw [z] at q
  exact ⟨_,_,i,_,_,g,(empty q).1,rfl,rfl⟩

variable {r : Nat} (p : Fin r → Two.Instr (Fin r)) (s : Two.Config (Fin r))

theorem universal :
    (∃T a,Event Penta.Fixed.source (seed (Penta.Fixed.input p s)) T a) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (detector Penta.Fixed.source (Penta.Fixed.input p s)).trans (Penta.Fixed.correct p s)

end Rule30.TrackChime.Frost.Flight.Stencil
