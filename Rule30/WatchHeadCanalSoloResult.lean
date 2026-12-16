import Rule30.WatchHeadCanalSoloMount

/-! For any chosen launch address of the five-rule Bobbin
program, its actual occupancy bit can be sent to the same fixed
column from arbitrarily far east. The chosen address and date
are installation parameters. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
open Fast (Clock)
open Compass.Pulse (Word)
variable (u : Word) (k n : Nat)

def sender := board Unison.origin (Unison.input u) (k+1)
def time := Unison.instant u k
def machine := Mount.clock (sender u k) k (time u k) n rfl

theorem fixed : pin (sender u k) k=pin Unison.origin k := by
  unfold sender board finite pin
  rw [Flare.Focus.location,Flare.Focus.location]

theorem loadedBobbin : (machine u k n).Loaded Unison.bobbin :=
  Mount.loaded _ _ _ _ _ (hardware Unison.origin Unison.bobbin (Unison.input u) Unison.loaded (k+1)).1

theorem early (i : Nat) (l : Flare.Focus.Path.live Unison.bobbin (Unison.input u) (i+1)) :
    let c := machine u k n
    let s := Flare.Focus.Path.state Unison.bobbin (Unison.input u) i
    let t := Flare.Focus.Path.elapsed Unison.bobbin (Unison.input u) i
    c.State s t ∧ c.parse (c.row t) (3*i) s.tape=true ∧
      ∃d,0<d ∧ (∀r,c.RawMove (Fast.shape Unison.bobbin) (c.row t) r ↔ r=d) ∧
      t+d=Flare.Focus.Path.elapsed Unison.bobbin (Unison.input u) (i+1) ∧
      c.State (CTS.next s) (t+d) :=
  Flare.Focus.Path.move (loadedBobbin u k n) rfl l

theorem addressed :
    pin (machine u k n) k+↑(time u k)=Gate.port (time u k) n := by
  rw [machine,Mount.address,Gate.entry,Int.sub_add_cancel]

theorem post :
    let c := machine u k n
    let e := Unison.elapsed Unison.bobbin (Unison.input u) k
    c.parse (c.row e) (3*k) (Unison.tape u k)=true ∧
      ((∃d,c.RawMove (Fast.shape Unison.bobbin) (c.row e) d) ↔ Unison.tape u k≠[]) := by
  let c := machine u k n
  let e := Unison.elapsed Unison.bobbin (Unison.input u) k
  have h : c.E+e=Queue.launch (3*k) (Unison.tape u k) := Unison.absolute ..
  have f : c.State (Flare.Focus.cfg Unison.bobbin (3*k) (Unison.tape u k)) e := ⟨3*k,rfl,h⟩
  exact ⟨(c.parsed h ..).mpr ⟨rfl,rfl⟩,(c.rawTransition (loadedBobbin u k n) f).1⟩

theorem selected :
    Gate.heard (machine u k n).x ↔ Unison.tape u k=[] := by
  change Gate.heard (Mount.board (sender u k) k (time u k) n) ↔ _
  rw [Mount.read,fixed]
  exact finiteTime Unison.origin Unison.bobbin (Unison.input u) (k+1) k (by omega)

theorem physical :
    let c := machine u k n
    Gate.heard c.x ↔ run c.x (time u k) (pin c k+↑(time u k))=false := by
  dsimp only
  rw [addressed]
  change Gate.heard (Gate.stage (time u k) n (Mount.source (sender u k) k (time u k) n)) ↔
    run (Gate.stage (time u k) n (Mount.source (sender u k) k (time u k) n)) _ _=false
  rw [Gate.alarm,Gate.restore,Gate.fixed _ _ _ _ (Int.le_refl _)]

theorem noMove :
    let c := machine u k n
    let e := Unison.elapsed Unison.bobbin (Unison.input u) k
    Gate.heard c.x ↔ ¬∃d,c.RawMove (Fast.shape Unison.bobbin) (c.row e) d := by
  dsimp only
  rw [selected,(post u k n).2,Classical.not_not]

set_option maxRecDepth 12000

theorem exteriors :
    (∀i<Gate.bound (time u k) n, (machine u k n).x i=Quick.Seven.Library.Steer.wall 0 i) ∧
    ∀i>Gate.entry (time u k) n+20-pin Unison.origin k,(machine u k n).x i=false := by
  refine ⟨Gate.lower _ _ _,?_⟩
  intro i hi
  have p := Mount.place Unison.origin k
  change pin Unison.origin k≤0 at p
  change Gate.stage (time u k) n (Mount.source (sender u k) k (time u k) n) i=false
  rw [Gate.upper _ _ _ _ (by omega),Mount.source,fixed]
  let j := i-Gate.entry (time u k) n+pin Unison.origin k
  have l : 20<j := by unfold j;omega
  change ((finite Unison.origin (k+1)).row (Queue.launch 0 (Unison.input u))) j=false
  rw [Clock.fixed _ _ j (by change 0≤j;omega)]
  change Unison.origin.row (offset Unison.origin (k+1)) j=false
  rw [Clock.fixed _ _ j (by change 0≤j;omega)]
  exact (Compass.Pulse.dark (x:=Unison.seed) (j:=20)
    (fun i h => by
      rw [Unison.seed,if_neg (by omega),Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (show 0x181103<2^21 by decide)
          (Nat.pow_le_pow_right (by decide) (by omega)))]) 1).2 j l

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
