import Rule30.CompassBellApertureSevenSoundPortSpoolSeal

/-! The command invariant uses a packet or a lock. The former closes
two blocks per lap, the latter one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
open Stride (lane rail)

def age : Q → Nat
  | .a => 106
  | .b => 111
  | .c => 117
  | .d => 123

def gap (q : Q) := 129-age q
def Inbound (x : Row) (b : Int) (q : Q) :=
  ∃y,Pulse y (b+41) ∧ run y (age q)=x

def End (x : Row) (b : Int) (q : Q) (a : Bool) :=
  if a then Seal x b q else Inbound x b q

structure Frame (x : Row) (q : Q) (i k : Nat) (a : Bool) : Prop where
  tip : End x (lane i+lane (rail k a)) q a
  valid : k=0 → a=false → q=.a
  live : k=0 → a=true → 0<i

variable {x : Row} {b : Int} {i k n t : Nat} {q : Q} {a : Bool}

theorem Inbound.lower (h : Inbound x b q) : Lower x b (tone q) := by
  obtain ⟨y,s,rfl⟩ := h
  have e := (s.transfer.1.1 (age q) (by cases q <;> decide)).1
  rw [show b+41-41=b by omega] at e
  exact e.phase (by cases q <;> decide)

theorem Inbound.first (h : Inbound x (lane n) q) :
    First x 0 (gap q+1677*n) ∧ Pulse (run x (gap q+1677*n)) 0 := by
  obtain ⟨y,s,rfl⟩ := h
  have e := s.arrival (1+13*n)
  have l : age q+gap q=129 := by cases q <;> decide
  rw [show lane n+41-41*↑(1+13*n:Nat)=0 by unfold lane;omega,
    show 129*(1+13*n)=age q+(gap q+1677*n) by omega,run_add] at e
  rw [First,run_add] at e
  refine ⟨⟨e.1.1,?_⟩,e.2⟩
  intro u hu
  rw [←run_add]
  exact e.1.2 _ (by omega)

theorem Inbound.slide (h : Inbound x b .d) : Inbound (run x 1660) (b-533) .a := by
  obtain ⟨y,s,rfl⟩ := h
  have u := (s.arrival 13).2
  rw [show b+41-41*↑(13:Nat)=b-533+41 by omega] at u
  exact ⟨_,u,by rw [←run_add,←run_add];rfl⟩

theorem End.lower (h : End x b q a) : Lower x b (tone q) := by
  cases a
  · exact Inbound.lower h
  exact (show Seal x b q from h).1.1

theorem End.more {r : Q} (h : End x b q a) (g : r≠.a) (l : age q+t=age r)
    (e : (tone q+t)%13=tone r) : End (run x t) b r a := by
  cases a
  · obtain ⟨y,s,rfl⟩ := (show Inbound _ _ _ from h)
    exact ⟨_,s,by rw [←run_add,l]⟩
  exact sealNext (show Seal _ _ _ from h).1 g e

theorem Frame.nextB (h : Frame x .a i k a) (g : ¬CTS.halted (state .a i k a)) :
    Frame (run x 5) .b i k a :=
  ⟨h.tip.more (by decide) (by decide) (by decide),by rintro rfl rfl;exact False.elim (g rfl),h.live⟩

theorem Frame.nextC (h : Frame x .b i k a) : Frame (run x 6) .c i k a :=
  ⟨h.tip.more (by decide) (by decide) (by decide),fun l e=>(by cases h.valid l e),h.live⟩

theorem Frame.nextD (h : Frame x .c i k a) : Frame (run x 6) .d i k a :=
  ⟨h.tip.more (by decide) (by decide) (by decide),fun l e=>(by cases h.valid l e),h.live⟩

theorem Frame.slide (h : Frame x .d i (k+1) a) :
    Frame (run x 1660) .a (i+1) k a := by
  refine ⟨?_,fun _ _=>rfl,fun _ _=>by omega⟩
  have e := h.tip
  cases a with
  | false =>
    have u := Inbound.slide e
    rwa [show lane i+lane (rail (k+1) false)-533=lane (i+1)+lane (rail k false)
      by simp [lane,rail];omega] at u
  | true =>
    have u := sealA (show Seal _ _ _ from e).1 (u:=1660) (by decide) (by decide)
    rwa [show lane i+lane (rail (k+1) true)=lane (i+1)+lane (rail k true)
      by simp [lane,rail];omega] at u

theorem Frame.returnA (h : Frame x .d i 0 true) : Frame (run x 9) .a i 0 true :=
  ⟨sharpen (show Seal _ _ _ from h.tip).1,fun _ _=>rfl,h.live⟩

theorem Frame.root (h : Frame x q i k a) : Lower x 0 (tone q) := by
  have e := h.tip.lower
  rw [show lane i+lane (rail k a)=0+lane (i+rail k a) by unfold lane;omega] at e
  exact Stride.behind e

theorem Frame.route (h : Frame x q i k a) :
    if a then ∀u,¬hit (run x u) 0 else
      First x 0 (gap q+1677*(i+2*k)) ∧ Pulse (run x (gap q+1677*(i+2*k))) 0 := by
  have e := h.tip
  cases a with
  | false =>
    rw [show lane i+lane (rail k false)=lane (i+2*k) by simp [lane,rail];omega] at e
    exact Inbound.first e
  | true =>
    have g := (show Seal _ _ _ from e).1.forever (13*(i+k))
    rw [show lane i+lane (rail k true)-41*↑(13*(i+k):Nat)=0 by simp [lane,rail];omega] at g
    exact g

theorem Frame.dark (h : Frame x q i k a) (l : a=true ∨ t≤gap q+1677*(i+2*k)) :
    Stride.Dark x t := by
  suffices e : ∀j<t,¬hit (run x j) 0 from fun j u=>
    (Stride.quietFace h.root e).2 j (by omega)
  cases a
  · have r := (show First x 0 _ ∧ _ from h.route).1
    exact fun j u=>r.2 j (Nat.lt_of_lt_of_le u (l.resolve_left (by decide)))
  exact fun j _=>h.route j

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
