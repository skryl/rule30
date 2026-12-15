import Rule30.CompassBellApertureSevenSoundPortStride

/-! Transport between the two read phases and the root station. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride
open Packet

def lane (n : Nat) : Int := 533*↑n
def phase (p : Bool) : Nat := if p then 6 else 8
def age (p : Bool) : Nat := if p then 98 else 126
def gap (p : Bool) : Nat := if p then 31 else 3

def Inbound (x : Row) (b : Int) (p : Bool) :=
  ∃y,Pulse y (b+41) ∧ run y (age p)=x

def rail (k : Nat) (a : Bool) := if a then k else 2*k
def End (x : Row) (b : Int) (p a : Bool) :=
  if a then Locked x b (phase p) else Inbound x b p

/-- n counts the 533-site intervals still to the west of the final
read location. The reader uses no distances in selecting its step. -/
structure Frame (x : Row) (b : Int) (p : Bool) (k : Nat) (a : Bool) : Prop where
  path : ∃n : Nat,b+lane k=lane n
  endpt : End x (b+lane (rail k a)) p a

variable {x : Row} {b : Int} {p a : Bool} {k n t : Nat}

theorem lockMore {u : Nat} (h : Locked x b t) (d : Nat) (r : (t+d)%13=u%13) :
    Locked (run x d) b u := by
  have e : Locked (run x d) b (t+d) := by
    clear r
    induction d with
    | zero => exact h
    | succ d ih => exact ih.step.2
  refine ⟨e.1.phase r,?_⟩
  rw [←r]
  exact e.2

theorem Inbound.wall (h : Inbound x b p) : Lower x b (phase p) := by
  obtain ⟨y,s,rfl⟩ := h
  have e := (s.transfer.1.1 (age p) (by cases p <;> decide)).1
  rw [show b+41-41=b by omega] at e
  exact e.phase (by cases p <;> decide)

theorem Inbound.first (h : Inbound x (lane n) p) :
    First x 0 (gap p+1677*n) ∧ Pulse (run x (gap p+1677*n)) 0 := by
  obtain ⟨y,s,rfl⟩ := h
  have e := s.arrival (1+13*n)
  have q : age p+gap p=129 := by cases p <;> decide
  rw [show lane n+41-41*↑(1+13*n:Nat)=0 by unfold lane;omega,
    show 129*(1+13*n)=age p+(gap p+1677*n) by omega,run_add] at e
  rw [First,run_add] at e
  refine ⟨⟨e.1.1,?_⟩,e.2⟩
  intro u hu
  rw [←run_add]
  exact e.1.2 _ (by omega)

theorem Inbound.slide (h : Inbound x b false) : Inbound (run x 1649) (b-533) true := by
  obtain ⟨y,s,rfl⟩ := h
  have q := (s.arrival 13).2
  rw [show b+41-41*↑(13:Nat)=b-533+41 by omega] at q
  exact ⟨_,q,by rw [←run_add,←run_add];rfl⟩

theorem Inbound.wait (h : Inbound x b true) : Inbound (run x 28) b false := by
  obtain ⟨y,s,rfl⟩ := h
  exact ⟨_,s,by rw [←run_add];rfl⟩

theorem End.wall (h : End x b p a) : Lower x b (phase p) := by
  cases a
  · exact Inbound.wall h
  exact (show Locked x b (phase p) from h).1

theorem Frame.slide (h : Frame x b false (k+1) a) : Frame (run x 1649) (b+533) true k a := by
  obtain ⟨⟨n,g⟩,e⟩ := h
  refine ⟨⟨n,by unfold lane at *;omega⟩,?_⟩
  cases a with
  | false =>
    have u := Inbound.slide e
    rwa [show b+lane (rail (k+1) false)-533=b+533+lane (rail k false) by simp [lane,rail];omega] at u
  | true =>
    have u := lockMore (u:=6) (show Locked _ _ 8 from e) 1649 (by decide)
    rwa [show b+lane (rail (k+1) true)=b+533+lane (rail k true) by simp [lane,rail];omega] at u

theorem Frame.wait (h : Frame x b true k a) :
    Frame (run x 28) b false k a := by
  refine ⟨h.path,?_⟩
  cases a
  · exact Inbound.wait h.endpt
  exact lockMore (show Locked _ _ 6 from h.endpt) 28 (by decide)

theorem Frame.hold (h : Frame x b false 0 true) : Frame (run x 11) b true 0 true :=
  ⟨h.path,lockMore (show Locked _ _ 8 from h.endpt) 11 (by decide)⟩

theorem Frame.write (h : Frame x b true 0 true) : Frame (run x 2) b false 0 true :=
  ⟨h.path,lockMore (show Locked _ _ 6 from h.endpt) 2 (by decide)⟩

theorem Frame.quiet (h : Frame x b p k a) :
    if a then ∀u, ¬hit (run x u) 0 else
      ∃n : Nat,b+lane k=lane n ∧ First x 0 (gap p+1677*(n+k)) ∧
        Pulse (run x (gap p+1677*(n+k))) 0 := by
  obtain ⟨⟨n,g⟩,e⟩ := h
  cases a with
  | false =>
    rw [show b+lane (rail k false)=lane (n+k) by simp [lane,rail] at *;omega] at e
    exact ⟨n,g,Inbound.first e⟩
  | true =>
    have v := (show Locked _ _ _ from e).forever (13*n)
    rw [show b+lane (rail k true)-41*↑(13*n:Nat)=0 by simp [lane,rail] at *;omega] at v
    exact v

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride
