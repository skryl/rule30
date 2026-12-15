import Rule30.CompassBellApertureSevenSoundPortChorusPhysical

/-!
This is an *external* restarting reader. Its appointments come from
the preceding raw Queue moves. It does not know a source date, a tape
or an anticipated flag. The relation separately checks that a command
is present at the end of a route.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus

def Route (c : Clock) (s : List Nat) : Nat → Nat → Prop
  | 0,n => n=0
  | j+1,n => ∃ m d, Route c s j m ∧ c.RawMove s (c.row m) d ∧ n=m+d

def Ticket (c : Clock) (s : List Nat) (j n : Nat) :=
  Route c s j n ∧ ∃ d,c.RawMove s (c.row n) d

def Heard (c : Clock) (s : List Nat) (i n : Nat) :=
  Ticket c s (command i) n ∧ Report (run c.x (c.P*n)) (spot c i n)

variable {p : CTS.Program} {w : Word} {c : Clock} {j n i : Nat}

theorem Route.age (h : Route c (shape p) j n) (g : c.Loaded p)
    (e : c.E=Queue.launch 0 w) :
    Path.live p w j ∧ n=Path.elapsed p w j := by
  induction j generalizing n with
  | zero =>
    rw [Route] at h
    exact ⟨fun _ l=>by omega,by simp [h,Path.elapsed,Path.state,iterateSource,CTS.initial]⟩
  | succ j ih =>
    obtain ⟨m,d,a,b,rfl⟩ := h
    obtain ⟨u,rfl⟩ := ih a
    obtain ⟨v,z⟩ := Path.reaches u
    rw [←e] at z
    have y : c.State (Path.state p w j) (Path.elapsed p w j) := ⟨3*j,v,z⟩
    have t := (c.rawTransition g y).1.mp ⟨d,b⟩
    have f : Path.live p w (j+1) := by
      intro k l
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|rfl
      · exact u _ r
      exact t
    obtain ⟨_,_,_,_,s,r,_⟩ := Path.move g e f
    exact ⟨f,by rwa [(s d).mp b]⟩

theorem route (h : Path.live p w j) (g : c.Loaded p)
    (e : c.E=Queue.launch 0 w) :
    Route c (shape p) j (Path.elapsed p w j) := by
  induction j with
  | zero => simp [Route,Path.elapsed,Path.state,iterateSource,CTS.initial]
  | succ j ih =>
    obtain ⟨_,_,d,_,s,r,_⟩ := Path.move g e h
    exact ⟨_,_,ih (fun k l=>h _ (by omega)),(s d).mpr rfl,r.symm⟩

theorem Ticket.age (h : Ticket c (shape p) j n) (g : c.Loaded p)
    (e : c.E=Queue.launch 0 w) :
    j≤n ∧ c.E+n=Queue.launch (3*j) (Path.state p w j).tape ∧
      (Path.state p w j).tape≠[] := by
  obtain ⟨u,rfl⟩ := h.1.age g e
  obtain ⟨v,z⟩ := Path.reaches u
  rw [←e] at z
  have y : c.State (Path.state p w j) (Path.elapsed p w j) := ⟨3*j,v,z⟩
  refine ⟨?_,z,(c.rawTransition g y).1.mp h.2⟩
  clear h y v z
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have := ih (fun k l=>u _ (by omega))
    have := Path.earlier g e u (i:=j) (by omega)
    omega

theorem ticket (h : Path.live p w (j+1)) (g : c.Loaded p) (e : c.E=Queue.launch 0 w) :
    Ticket c (shape p) j (Path.elapsed p w j) := by
  obtain ⟨_,_,d,_,s,_,_⟩ := Path.move g e h
  exact ⟨route (fun k l=>h _ (by omega)) g e,d,(s d).mpr rfl⟩

theorem Ticket.read (h : Ticket c (shape p) (command i) n) (g : c.Loaded p)
    (e : c.E=Queue.launch 0 w) (l : Local c i) (r : Report (run c.x (c.P*n)) (spot c i n)) :
    ∃ v,(Path.state p w (command i)).tape=true::v := by
  obtain ⟨_,z,u⟩ := h.age g e
  cases a : (Path.state p w (command i)).tape with
  | nil => contradiction
  | cons b v =>
    rw [a] at z
    have t := l.bit (n:=n) (b:=b) (v:=v) z
    rw [necessary r] at t
    exact ⟨v,by rw [t]⟩

theorem delivery (h : Ticket c (shape p) (command i) n) (g : c.Loaded p)
    (e : c.E=Queue.launch 0 w) (l : Local c i) {v : Word}
    (a : (Path.state p w (command i)).tape=target++v) :
    Heard c (shape p) i n := by
  have z := (h.age g e).2.1
  rw [a] at z
  exact ⟨h,l.trigger z⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus
