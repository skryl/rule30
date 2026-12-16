import Rule30.WatchHeadCanalLandingClock

/-! A single fixed tap selected by its rank, and any requested
number of strobes. The installation knows neither a head value
nor an emptiness predicate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
open Fast (Clock)
open Compass.Pulse (Word)

variable (p : CTS.Program) (w : Word) (a j d n : Nat)

def base := Flare.Focus.rawOrigin (Fast.raw p)
def origin := Flare.Focus.age (base p) a
def start := Flare.Focus.age (origin p a) (Queue.launch 0 w)
def ticks := (base p).P*d

def machine :=
  clock (start p w a) j (ticks p d) n (Flare.Focus.orderOf (Fast.raw p)) (Flare.Focus.power _)

theorem header : (machine p w a j d n).Loaded p :=
  loaded _ _ _ _ _ _ (Flare.Focus.agedLoaded _ _ (Flare.Focus.agedLoaded _ _ (Flare.Focus.literal p)))

theorem placed :
    (machine p w a j d n).tap j+↑(ticks p d)=Solo.Gate.port (ticks p d) n := by
  rw [machine,address,Solo.Gate.entry,Int.sub_add_cancel]

theorem relay :
    Solo.Gate.heard (machine p w a j d n).x ↔
      (machine p w a j d n).row d ((machine p w a j d n).tap j)=false := by
  change Solo.Gate.heard (board (start p w a) j (ticks p d) n) ↔ _
  rw [read]
  apply iff_of_eq
  apply congrArg (· = false)
  exact (sampled _ _ _ _ _ _ (Nat.le_refl j) (ticks p d)).symm

theorem atRank {i : Nat} (l : i≤j) (r : Nat) :
    let c := machine p w a j d n
    c.row r (c.tap i)=(origin p a).row (Queue.launch 0 w+r) ((origin p a).tap i) := by
  refine Eq.trans (sampled _ _ _ _ _ _ l (ticks p r)) ?_
  change (start p w a).row r ((start p w a).tap i)=_
  rw [start,Flare.Focus.aged,Flare.Focus.location]

theorem status {k : Nat} (e : d=Unison.elapsed p w k) :
    let c := machine p w a j d n
    let v := Unison.tapeAt p w k
    c.parse (c.row d) (3*k) v=true ∧
      ((∃r,c.RawMove (Fast.shape p) (c.row d) r) ↔ v≠[]) := by
  let c := machine p w a j d n
  have h : c.E+d=Queue.launch (3*k) (Unison.tapeAt p w k) := by
    rw [e]
    exact Unison.absolute ..
  have f : c.State (Flare.Focus.cfg p (3*k) (Unison.tapeAt p w k)) d := ⟨3*k,rfl,h⟩
  exact ⟨(c.parsed h ..).mpr ⟨rfl,rfl⟩,(c.rawTransition (header p w a j d n) f).1⟩

theorem prior (i : Nat) (l : Flare.Focus.Path.live p w (i+1)) :
    let c := machine p w a j d n
    let s := Flare.Focus.Path.state p w i
    let t := Flare.Focus.Path.elapsed p w i
    c.State s t ∧ c.parse (c.row t) (3*i) s.tape=true ∧
      ∃r,0<r ∧ (∀u,c.RawMove (Fast.shape p) (c.row t) u ↔ u=r) ∧
      t+r=Flare.Focus.Path.elapsed p w (i+1) ∧ c.State (CTS.next s) (t+r) :=
  Flare.Focus.Path.move (header p w a j d n) rfl l

def right := Solo.Gate.entry (ticks p d) n+(↑(Fast.raw p).length+2)-(base p).tap j

theorem borders :
    (∀i<Solo.Gate.bound (ticks p d) n,
      (machine p w a j d n).x i=Quick.Seven.Library.Steer.wall 0 i) ∧
    ∀i≥right p j d n,(machine p w a j d n).x i=false := by
  refine ⟨Solo.Gate.lower _ _ _,?_⟩
  let b := base p
  let m : Int := ↑(Fast.raw p).length+2
  have h : Flare.Focus.origin b m := Flare.Focus.room _
  have h' : Flare.Focus.origin (origin p a) m :=
    ⟨h.1,Flare.Focus.blank b m h (b.P*a)⟩
  intro i hi
  have o : b.tap j≤b.d := by unfold Clock.tap;omega
  have g := h.1
  change Solo.Gate.entry (ticks p d) n+m-b.tap j≤i at hi
  change board (start p w a) j (ticks p d) n i=false
  rw [board,Solo.Gate.upper _ _ _ _ (by omega),source,start,Flare.Focus.location,origin,Flare.Focus.location]
  exact Flare.Focus.blank _ _ h' ((origin p a).P*Queue.launch 0 w) _ (by change m≤_+b.tap j;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
