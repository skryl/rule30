import Rule30.CompassBellApertureSevenSoundPortEscortCode

/-!
An event-driven decision. Start with the 56 guard sites and the
receiver pair. After repair keep watching the same receiver site.
At the first lost beat, wait two ticks and read the decision.
Neither the duration nor the tap or program lengths enter Ring.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Tide (address crest pivot spot)
open Pulse (Word)
open Ruler (frame)

def Lost (x : Row) (q : Int) (s : Nat) :=
  run x s (q-57)≠drive s

def FirstLoss (x : Row) (q : Int) (s : Nat) :=
  139≤s ∧ Lost x q s ∧ ∀u<s,¬Lost x q u

def Ring (x : Row) (q : Int) :=
  Heard x q ∧ ∃s, FirstLoss x q s ∧ Lost x q (s+2)

def Decision (x : Row) (q : Int) (s : Nat) (b : Bool) :=
  Heard x q ∧ FirstLoss x q s ∧ (Lost x q (s+2) ↔ b=true)

variable {c : Clock} {i m n : Nat} {v : Word} {q : Int} {x : Row} {s t : Nat} {b : Bool}

theorem FirstLoss.unique (a : FirstLoss x q s) (h : FirstLoss x q t) : s=t := by
  rcases Nat.lt_trichotomy s t with l|e|l
  · exact False.elim (h.2.2 _ l a.2.1)
  · exact e
  exact False.elim (a.2.2 _ l h.2.1)

theorem Decision.read (a : Decision x q s b) : Ring x q ↔ b=true := by
  constructor
  · rintro ⟨_,j,g,h⟩
    rw [g.unique a.2.1] at h
    exact a.2.2.mp h
  intro g
  exact ⟨a.1,s,a.2.1,a.2.2.mpr g⟩

theorem Decision.physical (e : Decision (c.row n) (pivot c i) s b) :
    Decision (run c.x (c.P*n)) (spot c i n) s b := by
  have z : Heard (run c.x (c.P*n)) (spot c i n) := by
    have g : Signal (c.row n) (pivot c i) 0 := by
      refine ⟨e.1,?_⟩
      intro u l
      rw [e.1.2.1 _ (by omega),drive,if_pos (by omega)]
    exact (rawZero g).1
  have f (u : Nat) : Lost (run c.x (c.P*n)) (spot c i n) u ↔ Lost (c.row n) (pivot c i) u := by
    rw [Lost,Lost,Clock.row,shift,spot,show pivot c i-57+↑(c.P*n:Nat)=pivot c i+↑(c.P*n:Nat)-57 by omega]
  exact ⟨z,⟨e.2.1.1,(f s).mpr e.2.1.2.1,fun u g h=>e.2.1.2.2 _ g ((f u).mp h)⟩,
    (f _).trans e.2.2⟩
where
  rawZero (g : Signal (c.row n) (pivot c i) 0) :
      Signal (run c.x (c.P*n)) (spot c i n) 0 := (signalAt ..).mp g

theorem Equipped.single (a : Equipped c i) (h : c.E+n=stamp i) :
    Decision (run c.x (c.P*n)) (spot c i n) (duration c i+1) true := by
  have r := raw.mp (a.fixed.live h).2
  have d := (span c i).1
  obtain ⟨l,u⟩ := a.first h
  apply Decision.physical
  refine ⟨r.1,⟨by omega,?_,?_⟩,?_⟩
  · simp [Lost,l]
  · intro j p b
    exact b (r.2 _ (by omega))
  rw [Lost,show duration c i+1+2=duration c i+3 by omega,u]
  simp

theorem Equipped.repeat (a : Equipped c i) (h : c.E+n=Queue.launch (address i) (crest++false::v)) :
    Strip (run c.x (c.P*n)) (spot c i n) ∧
    Decision (run c.x (c.P*n)) (spot c i n) (duration c i) false := by
  have g := later h
  have s := span c i
  have r : Signal (c.row n) (pivot c i) (duration c i-1) ∧ Strip (c.row n) (pivot c i) :=
    placed ⟨a.fixed.1.1,fun u l=>a.fixed.1.2 u (by omega)⟩ a.fixed.2 (by omega)
      (fun z l=>g.2 z (by omega))
  refine ⟨stripAt _ _ _ r.2,?_⟩
  apply Decision.physical
  refine ⟨r.1.1,⟨by omega,?_,?_⟩,?_⟩
  · have t := (Ruler.front g (duration c i)).1
    rw [frame,frame,show endRay c i+↑(duration c i)=pivot c i-57 by omega,
      a.fixed.1.2 _ (Nat.le_refl _)] at t
    exact t
  · intro j l b
    exact b (r.1.2 _ (by omega))
  rw [Lost,a.train h];simp

theorem noTurn (a : Calibrated c i) (h : c.E+n=Queue.launch (address i) (false::v)) :
    ¬Heard (run c.x (c.P*n)) (spot c i n) := by
  intro g
  exact Bool.false_ne_true ((necessary g).symm.trans (ordinary a h))

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
