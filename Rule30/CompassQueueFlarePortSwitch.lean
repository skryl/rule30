import Rule30.CompassQueueFlarePortPulse
import Rule30.CompassQueueFlareSwitchResult

/-! One detector on all the Switch rows. The grounded input pair
alone has arbitrarily many false contacts. It recurs indefinitely
on the silent cycle and on the empty installation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
open Pulse (Word)
open Relay (tape)

def Flat (x : Row) (t : Nat) :=
  ∀ i<20,run x t i=bit (47+(i-site 0)+39*↑t)

variable {x : Row} {t n u : Nat} {c p : Int}

theorem flat (h : Base x (site 0) 47) (g : Base (run x t) c p) (z : 20≤c) : Flat x t := by
  intro i hi
  let j := i-143*(↑t+1)
  rw [g _ (by omega),same (i:=p+(i-c)) (j:=p+(j-c)) (by unfold j;omega),
    ←g j (by unfold j;omega),h.below _ _ (by unfold j site;omega)]
  exact same (by unfold j;omega)

theorem Flat.rest (h : Flat x 0) : Rest x (site 0) := by
  apply restOfBase
  intro i hi
  exact Eq.trans (h _ (by unfold site at hi;omega)) (same (by omega))

theorem Flat.veto (h : Flat x t) (e : t%11=5 ∨ t%11=8) :
    raw (run x t) (site 0) ∧ ¬phase (run x t) (site 0) := by
  have w (k : Int) (a : k<11) : run x t (site 0+k)=bit (47+k+39*↑(t%11)) := by
    rw [h _ (by unfold site;omega)]
    exact same (by omega)
  rw [raw,phase,w _ (by decide),w _ (by decide),show site 0-6=site 0+(-6) by omega,
    show site 0-3=site 0+(-3) by omega,w _ (by decide),w _ (by decide)]
  rcases e with g|g <;> rw [g] <;> decide

theorem shielded (h : Base x (site 0) 47) (g : Key.Open (run x t) n false)
    (z : 26*↑t+71≤3*Key.address n) (u : Nat) (e : u<t+3 ∨ ¬rings x) :
    Flat x u := by
  by_cases l : u≤t
  · have v : Key.Open (run (run x u) (t-u)) n false := by
      rw [←run_add,Nat.add_sub_of_le l]
      exact g
    obtain ⟨a,j,q,w⟩ := Key.displacement v
    have r : -11≤Key.correction j := by unfold Key.correction;repeat' first | split | omega
    rw [show Key.correction (Key.index false)=0 from rfl] at w
    exact flat h q.1 (by omega)
  by_cases f : u<t+3
  · have d : Base (run x u) (Key.address n-↑(u-t:Nat)) (37+38*↑(u-t:Nat)) := by
      intro i hi
      rw [show u=t+(u-t) by omega,run_add,(Key.base g).below _ _ (by omega)]
      congr 1
      omega
    exact flat h d (by omega)
  have s := (Key.socket g).1
  have b : run (run x t) 3 (terminal (n+1))=true := by
    cases a : run (run x t) 3 (terminal (n+1)) with
    | true => rfl
    | false =>
      obtain ⟨k,v⟩ := (s.sent a).rings
      exact False.elim ((e.resolve_left f) ⟨t+3+k,by rw [run_add,run_add];exact v⟩)
  have r := (s.protected b (u-(t+3))).1
  rw [←run_add,←run_add,←Nat.add_assoc,Nat.add_sub_of_le (by omega)] at r
  exact flat h r (by unfold Key.address at z;omega)

def opensAfter (w : Word) := w.length-1+Switch.delay (w.length-1)

theorem fundamental (w : Word) (u : Nat)
    (e : u<opensAfter w+3 ∨ ¬rings (Switch.code.row w)) :
    Flat (Switch.code.row w) u := by
  rw [Switch.encoded] at e ⊢
  apply shielded (Switch.wall _ _) (Switch.key _ _) _ _ e
  unfold Switch.delay Switch.index Key.address gate
  split <;> omega

theorem connected (w : Word) : Rest (Switch.code.row w) (site 0) :=
  (fundamental w 0 (.inl (by omega))).rest

theorem contacts (w : Word) (u : Nat) (g : u%11=5 ∨ u%11=8)
    (e : u<opensAfter w+3 ∨ ¬rings (Switch.code.row w)) :
    raw (run (Switch.code.row w) u) (site 0) ∧
      ¬phase (run (Switch.code.row w) u) (site 0) :=
  (fundamental w u e).veto g

theorem stationary (w : Word) (s : Nat) :
    first (Switch.code.row w) s ↔
      ∃ t,firstPulse (Switch.code.row w) (site 0) t ∧ s=t+31 := by
  rw [(connected w).delay]

theorem firstAt {w : Word} (b : first (Switch.code.row w) (t+31)) :
    firstPulse (Switch.code.row w) (site 0) t := by
  obtain ⟨u,v,g⟩ := (stationary _ _).mp b
  rwa [show t=u by omega]

theorem forever {w : Word} (e : ¬rings (Switch.code.row w)) (u : Nat) :
    ¬pulse (run (Switch.code.row w) u) (site 0) ∧
    ((u%11=5 ∨ u%11=8) → raw (run (Switch.code.row w) u) (site 0)) :=
  ⟨fun p => e ((connected w).alarm.mpr ⟨u,p⟩),fun h => (contacts w u h (.inr e)).1⟩

theorem off (w : Word) (h : w=[] ∨ w=[false]) (u : Nat) :
    ¬pulse (run (Switch.code.row w) u) (site 0) ∧
    ((u%11=5 ∨ u%11=8) → raw (run (Switch.code.row w) u) (site 0)) := by
  apply forever
  rw [←Prefix.hears]
  exact (Switch.shortOff w h).1

theorem short : firstPulse (Switch.code.row [true]) (site 0) 1890 :=
  firstAt Switch.hit

theorem long (m : Nat) :
    firstPulse (Switch.code.row (tape m true)) (site 0) (394+209*Switch.depth m) := by
  apply firstAt
  rw [show 394+209*Switch.depth m+31=425+209*Switch.depth m by omega]
  exact Switch.sent m

theorem live (m u : Nat) :
    ¬pulse (run (Switch.code.row (tape m false)) u) (site 0) ∧
    ((u%11=5 ∨ u%11=8) → raw (run (Switch.code.row (tape m false)) u) (site 0)) :=
  forever (Switch.quiet m) u

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
