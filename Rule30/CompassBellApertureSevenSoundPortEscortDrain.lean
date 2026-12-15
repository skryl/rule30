import Rule30.CompassBellApertureSevenSoundPortEscortPath
import Rule30.CompassBellCrestDrain

/-!
The final one of Drain occupies the last raw slot alone. Its
successor has an even index, so two-packet spacing loses no
terminal event. The original program and input are unrestricted.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort.Source
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock)

abbrev sender (p : Plan.Target) := Bell.Crest.Scan.compiled p
abbrev input (p : Plan.Target) (w : Word) := Drain.seed p w
abbrev halt (p : Plan.Target) (w : Word) :=
  Halts CTS.next p.marked (CTS.initial p.prog w)

variable (p : Plan.Target) (w : Word)

theorem high (s : CTS.Config (Drain.compile p)) :
    (sender p).marked s ↔ (Drain.machine p).high s := by
  change (s.phase=(sender p).mark ∧ _) ↔ (s.phase.val+1=(Drain.machine p).period ∧ _)
  refine and_congr_left' ?_
  rw [Fin.ext_iff]
  change s.phase.val=(Drain.machine p).period-1 ↔ _
  have := (Drain.machine p).period_pos
  omega

theorem corresponds (j : Nat) :
    (sender p).marked (Tide.Source.original (sender p) (input p w) j) ↔
      (Drain.machine p).high (Drain.trace p w j) :=
  high p (Drain.trace p w j)

theorem accept {j : Nat} (h : (sender p).marked (Tide.Source.original (sender p) (input p w) j)) :
    halt p w :=
  (Drain.pulse p w).mpr ⟨j,(corresponds p w j).mp h⟩

theorem terminal {j : Nat} (f : Drain.Final p w j) : Solo (sender p) (input p w) j := by
  refine ⟨⟨(corresponds p w j).mpr ?_,?_⟩,?_⟩
  · change (Drain.machine p).high (Drain.Machine.path (Drain.initial p w) j)
    rw [f.final]
    exact (Drain.machine p).high_terminal
  · intro k l e
    have h := (corresponds p w k).mp e
    exact (Nat.ne_of_lt ((f.earlier k l).2.2 h.2)) h.1
  change (Drain.Machine.path (Drain.initial p w) j).tape=[true]
  rw [f.final];rfl

theorem even {j : Nat} (f : Drain.Final p w j) :
    ∃i,2*i=index (sender p) j := by
  have d : 2∣(Drain.machine p).period :=
    Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right 2 p.prog.size) _
  have b := Drain.normalized p w j f
  have c := Nat.dvd_add d (Nat.dvd_trans d b)
  rw [←Nat.add_assoc] at c
  obtain ⟨i,l⟩ := c
  exact ⟨i,l.symm⟩

abbrev program := (Tide.Source.source (sender p) (input p w)).prog
abbrev key := Tide.Source.key (sender p)
abbrev rules := Tide.Source.rules (sender p) (input p w)
abbrev board := Escort.infinite (program p w) (key p)
abbrev finite (l : Nat) := Escort.clock (program p w) l (key p)

theorem ready : installed (sender p) (input p w) (board p w) :=
  ⟨Escort.fullLoaded _ _,rfl⟩
theorem prefixReady (l : Nat) : installed (sender p) (input p w) (finite p w l) :=
  ⟨Escort.loaded _ _ _,rfl⟩

theorem recognizes :
    halt p w ↔ ∃ i n,Report (board p w) (rules p w) (2*i) n := by
  constructor
  · intro h
    obtain ⟨j,_,f⟩ := Drain.terminal p w h
    obtain ⟨i,s⟩ := even p w f
    refine ⟨i,_,((terminal p w f).exact (ready p w) (Escort.unlimited _ _ _)).mpr ⟨s,rfl⟩⟩
  rintro ⟨i,n,r⟩
  obtain ⟨j,_,h⟩ := marked (ready p w) (Escort.unlimited _ _ _).fixed r
  exact accept p w h

theorem onPrefix :
    halt p w ↔ ∃ i n,Report (finite p w i) (rules p w) (2*i) n := by
  constructor
  · intro h
    obtain ⟨j,_,f⟩ := Drain.terminal p w h
    obtain ⟨i,s⟩ := even p w f
    refine ⟨i,_,((terminal p w f).exact (prefixReady p w i)
      (Escort.installed _ _ _ (Nat.le_refl _))).mpr ⟨s,rfl⟩⟩
  rintro ⟨i,n,r⟩
  obtain ⟨j,_,h⟩ := marked (prefixReady p w _)
    (Escort.installed _ _ _ (Nat.le_refl _)).fixed r
  exact accept p w h

theorem distinct {i n k m : Nat}
    (a : Report (board p w) (rules p w) (2*i) n)
    (b : Report (board p w) (rules p w) (2*k) m) : i=k ∧ n=m := by
  obtain ⟨j,_,f⟩ := Drain.terminal p w ((recognizes p w).mpr ⟨_,_,a⟩)
  have s := terminal p w f
  obtain ⟨d,rfl⟩ := (s.exact (ready p w) (Escort.unlimited _ _ _)).mp a
  obtain ⟨g,rfl⟩ := (s.exact (ready p w) (Escort.unlimited _ _ _)).mp b
  have u : i=k := by omega
  rw [u];exact ⟨rfl,rfl⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort.Source
