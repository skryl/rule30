import Rule30.CompassBellApertureSevenSoundPortMeetFrame

/-! Literal head and write data. The tapes share a periodic body.
Their ends and emptiness pins are independent. The first changed
bit in each direction recovers that tape's residual length. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)
open Spool (Q program)

def mode (x : Row) : Q :=
  if x (-3) then (if x (-2) then .c else .a)
  else (if x (-1) then .b else .d)

def ready (x : Row) := decide (mode x=.a)
def port (z : Bool) : Int := if z then 16 else 7
def vacant (x : Row) (z : Bool) := ready x && x (port z)
def head (x : Row) (z : Bool) := if vacant x z then none else some (x (-3))
def write (x : Row) (z : Bool) :=
  if ready x && !vacant x z then [x (-3),x (-2)] else []
def rank (z : Bool) (m n : Nat) := if z then n else m
def site (z : Bool) (q : Q) := if z then eastSite q else westSite q
def tape (q : Q) (k : Nat) := Spool.tape q 0 k false

def Reads (x : Row) (z : Bool) (w : List Bool) :=
  ∃k, firstAt (site z (mode x)) x (mode x) k ∧ tape (mode x) k=w

structure Correct (x : Row) (z : Bool) (c : CTS.Config program) : Prop where
  command : Spool.tag (mode x)=c.phase
  bit : head x z=c.tape.head?
  pair : write x z=Spool.issued c
  all : Reads x z c.tape

variable {x : Row} {q : Q} {m n j k : Nat} {z : Bool} {c : CTS.Config program}

theorem Reads.unique {a b : List Bool} (u : Reads x z a) (v : Reads x z b) : a=b := by
  obtain ⟨_,f,rfl⟩ := u
  obtain ⟨_,g,rfl⟩ := v
  rw [f.unique g]

theorem Correct.empty (h : Correct x z c) : vacant x z=true ↔ CTS.halted c := by
  have e := h.bit
  rw [CTS.halted]
  cases f : vacant x z <;> cases l : c.tape <;> simp [head,f,l] at e ⊢

theorem found (l : j≤m) (h : j≤n) (z : Bool) (q : Q) :
    firstAt (site z q) (run (row m n) (atTime j q)) q (rank z m n-j) := by
  cases z
  · exact findWest l h q
  exact findEast l h q

theorem zero (l : j≤m) (h : j≤n) (z : Bool) :
    run (row m n) (date j) (port z)=decide (rank z m n=j) := by
  have a := found l h z .a
  have c : site z .a 0=port z := by cases z <;> rfl
  have e : Compare.base (port z-41*↑(phase .a))=false := by cases z <;> decide +kernel
  have v : j≤rank z m n := by unfold rank;split <;> omega
  by_cases f : rank z m n=j
  · have u := a.2
    rw [f,Nat.sub_self,c,changed,e] at u
    rw [decide_eq_true f]
    simpa only [atTime,delay,Nat.add_zero,show ∀x : Bool,(x != false)=x by decide] using u
  have u := a.1 0 (by omega)
  rw [c,changed,e] at u
  rw [decide_eq_false f]
  simpa only [atTime,delay,Nat.add_zero,show ∀x : Bool,(x != false)=x by decide] using u

def Valid (m n j : Nat) (q : Q) :=
  j≤m ∧ j≤n ∧ (q=.a ∨ (j<m ∧ j<n))

theorem pins (v : Valid m n j q) :
    let x := run (row m n) (atTime j q)
    mode x=q ∧ x (-3)=decide (q=.a ∨ q=.c) ∧ x (-2)=decide (q=.c) := by
  have u := limits q
  have p (i : Nat) (hi : i≤3) : run (row m n) (atTime j q) (0-↑i)=ground (phase q) i := by
    obtain ⟨l,h,d⟩ := v
    by_cases b : j=m
    · subst j
      have r : q=.a := by rcases d with e|⟨e,_⟩;exact e;omega
      subst q
      rw [show atTime m .a=date m by rfl,split h,Sentry.flip,Tower.trial,if_neg (by omega)]
      exact (steady (n:=n) (t:=date m) (by unfold date contact;omega)).phase (u:=11) (by unfold date;omega) i
    rw [(left l n q).2 _ (by unfold westSite;omega)]
    exact (steady (n:=n) (t:=atTime j q)
      (by unfold atTime date contact;omega)).phase (u:=phase q) (by simp only [timePhase,phase,Nat.mod_mod]) i
  dsimp only [mode]
  rw [show (-3:Int)=0-↑(3:Nat) by decide,p _ (by decide),
    show (-2:Int)=0-↑(2:Nat) by decide,p _ (by decide),
    show (-1:Int)=0-↑(1:Nat) by decide,p _ (by decide)]
  cases q <;> decide +kernel

theorem correct (v : Valid m n j q) (z : Bool) :
    Correct (run (row m n) (atTime j q)) z (Spool.state q 0 (rank z m n-j) false) := by
  obtain ⟨l,h,d⟩ := v
  obtain ⟨u,g,f⟩ := pins (m:=m) (n:=n) (j:=j) (q:=q) ⟨l,h,d⟩
  have e := found l h z q
  refine ⟨by rw [u];rfl,?_,?_,?_⟩
  case refine_3 =>
    rw [Reads,u]
    exact ⟨_,e,rfl⟩
  all_goals
    have a : j≤rank z m n := by unfold rank;split <;> omega
    have r : run (row m n) (atTime j .a) (port z)=decide (rank z m n=j) := zero l h z
    by_cases b : rank z m n=j
    · have w : q=.a := by
        rcases d with w|⟨w,y⟩
        · exact w
        unfold rank at b;split at b <;> omega
      subst q
      simp only [head,write,vacant,ready,u,r,b,Nat.sub_self]
      rfl
    rw [show rank z m n-j=rank z m n-j-1+1 by omega]
    cases q <;> simp only [head,write,vacant,ready,u,r,g,f,decide_eq_false b,
      Spool.issued,Spool.state,Spool.tape,Spool.stack,List.head?,List.headD] <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
