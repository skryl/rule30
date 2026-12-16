import Rule30.TrackChimeFrostFlightParityRun

/-! The fixed auxiliary receiver reports on the second packet
of an empty station, followed by the unit-speed return to site zero. -/
namespace Rule30.TrackChime.Frost.Flight.Parity
open HiddenTile.Ivy.Fifo (Word)
open Online (At gapAt period)
set_option Elab.async false
set_option maxHeartbeats 500000

open HiddenTile.Ivy.Fifo (line)
def Output (start : Nat) (P : CTS.Program) (f : Stream) (T : Nat) :=
  ∃i n hot,Station P f i n hot ∧ f (n+unitAt i)≠parity i ∧
    T=start+2*(n+unitAt i)+i+i

def Receives (w : Word) (f : Stream) := ∀n,Message w n (dueAt w n 0) (f n)

variable {w : Word} {i n : Nat} {hot : Bool} {f : Stream} {P : CTS.Program}

theorem supplied (w : Word) (f : Stream) : Receives w f ↔ Feed w f := by
  simp [Receives,Feed,delivery]

theorem always (w : Word) : ∃f,Receives w f := by
  obtain ⟨f,h⟩ := available w;exact ⟨f,(supplied w _).mpr h⟩

theorem stopped (h : Feed w f) (s : Station P f i n hot) :
    f (n+unitAt i)≠parity i ↔ line P w i=[] := by
  obtain ⟨_,rfl,_⟩ := sound h s
  have g := Online.atStart P w i
  cases e : line P w i with
  | nil =>
    rw [e] at g
    rw [empty h g];simp
  | cons b u =>
    rw [e] at g
    rw [live h g];simp

theorem onset (h : Feed w f) {T : Nat} (a : Output (age w) P f T) :
    ∃i,Online.Good P w i ∧ line P w i=[] ∧
      T=age w+2*(Online.start P w i+unitAt i)+i+i := by
  obtain ⟨i,n,k,s,z,t⟩ := a
  obtain ⟨y,rfl,_⟩ := sound h s
  exact ⟨i,y,(stopped h s).mp z,t⟩

theorem unique (h : Receives w f) {T t : Nat}
    (a : Output (age w) P f T) (b : Output (age w) P f t) : T=t := by
  have g := (supplied w f).mp h
  obtain ⟨i,y,z,v⟩ := onset g a
  obtain ⟨j,e,l,u⟩ := onset g b
  by_cases r : i<j
  · exact (Online.live _ _ j e _ r z).elim
  by_cases r : j<i
  · exact (Online.live _ _ i y _ r l).elim
  rw [show i=j by omega] at v
  exact v.trans u.symm

theorem correct (h : Receives w f) (P : CTS.Program) :
    (∃T,Output (age w) P f T) ↔ Halts CTS.next CTS.halted (CTS.initial P w) := by
  have g := (supplied w f).mp h
  constructor
  · rintro ⟨T,a⟩
    obtain ⟨i,_,e,_⟩ := onset g a
    exact ⟨i,e⟩
  intro k
  obtain ⟨c,v⟩ := (Online.correct P w).mpr k
  obtain ⟨i,a,e,_⟩ := Online.provenance _ _ _ v
  have walk (j : Nat) (l : j≤i) : ∃m,Station P f j (Online.start P w j) m := by
    induction j with
    | zero => rw [Online.start,immediate];exact ⟨_,.initial⟩
    | succ j ih =>
      obtain ⟨_,s⟩ := ih (by omega)
      exact advance g s (Online.live _ _ _ a _ l)
  obtain ⟨m,s⟩ := walk i (by omega)
  exact ⟨_,i,_,m,s,(stopped g s).mpr e,rfl⟩

variable {r : Nat} (q : Fin r → Two.Instr (Fin r)) (s : Two.Config (Fin r))

theorem universal (h : Receives (Penta.Fixed.input q s) f) :
    (∃T,Output (age (Penta.Fixed.input q s)) Penta.Fixed.source f T) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (correct h Penta.Fixed.source).trans (Penta.Fixed.correct q s)

end Rule30.TrackChime.Frost.Flight.Parity
