import Rule30.WatchHeadCanalCablePacket
import Rule30.CompassQueueFlareHeartbeatPrograms
import Rule30.CompassQueueFlareKeyToggle

/-! A stationary oscillator attached to an independent Cable packet.
The receiver is built on the bare period-28 medium and can be
installed before the sender has been selected. -/
namespace Rule30.Cable.Oscillator
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

def count (T : Nat) := 8*T+10
def pin (T : Nat) := Key.tap (count T)
def home (T : Nat) := pin T+↑T-1
def seam (T : Nat) := pin T-↑T
def nose (T t : Nat) := home T+port t
def line (T : Nat) := translate cold (home T)
def idle (T : Nat) := Key.load (line T) T (count T) true
def attach (T : Nat) (x : Row) : Row := fun i =>
  if i<seam T then idle T i else translate x (home T) i
def front (T u t : Nat) := home T+cut u t

variable (T : Nat)

theorem coordinate : pin T=159+104*↑T := by
  unfold pin Key.tap Key.address gate count
  omega

theorem destination : nose T T=pin T := by unfold nose home port;omega

theorem lineAfter (t : Nat) (i : Int) (h : seam T+↑t≤i) :
    run (idle T) t i=run cold t (i-home T) := by
  rw [idle,Key.saved _ _ _ _ _ _ h,line,translated]

theorem carries (x : Row) (t : Nat) (i : Int) (h : seam T+↑t≤i) :
    run (attach T x) t i=run x t (i-home T) := by
  have a : ∀j≥seam T,attach T x j=translate x (home T) j := fun _ l => if_neg (by omega)
  have g := Ruler.same a t (i-↑t) (by omega)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,translated] at g
  exact g

variable {x : Row} {u : Nat}

theorem initial (h : joins x u) (i : Int) (e : i≤home T-↑(28*u:Nat)) :
    attach T x i=idle T i := by
  rw [attach]
  split
  · rfl
  rename_i hi
  have g := lineAfter T 0 i (by omega)
  exact (before h (i-home T) (by omega)).trans g.symm

theorem protectedAt (h : joins x u) (g : 30*u≤T)
    (t : Nat) (e : t≤u) (i : Int) (l : i≤front T u t) :
    run (attach T x) t i=run (idle T) t i := by
  by_cases a : seam T+↑t≤i
  · rw [carries T x t i a,lineAfter T t i a]
    exact intact h t e _ (by unfold front at l;omega)
  have f := (Sluice.ordinary (attach T x) (home T-↑(28*u:Nat)+1) u).west
    (x:=idle T) (fun j b => initial T h j (by omega))
  exact f t e i (by unfold home;unfold seam at a;omega)

theorem agreement (h : joins x u) (g : 30*u≤T)
    (t : Nat) (i : Int) (l : i≤front T u t) :
    run (attach T x) t i=run (idle T) t i := by
  by_cases e : t≤u
  · exact protectedAt T h g t e i l
  have a : ∀j<home T-↑u+1,run (run (attach T x) u) 0 j=run (idle T) u j :=
    by intro j b;rw [run];exact protectedAt T h g u (by omega) j (by unfold front cut;omega)
  have q := (Sluice.ordinary (run (attach T x) u) (home T-↑u+1) (t-u)).west (x:=run (idle T) u) a
    (t-u) (by omega) i (by unfold front cut at l;omega)
  rwa [←run_add,←run_add,Nat.add_sub_of_le (by omega : u≤t)] at q

theorem untouched (h : joins x u) (g : 30*u≤T) (p : 0<u)
    (t : Nat) (e : t<T) (i : Int) (l : i≤pin T) :
    run (attach T x) t i=run (idle T) t i := by
  apply agreement T h g
  unfold front home cut
  omega

theorem arrival (h : joins x u) (g : 30*u≤T) (a : 4∣u) (b : 4∣T) :
    run (attach T x) T (pin T)=run x u (port u) := by
  rw [carries T x _ _ (by unfold seam;omega),
    show pin T-home T=port T by unfold home port;omega]
  exact deliver h a b (by omega)


theorem openGate (h : joins x u) (g : 30*u≤T) :
    Key.Open (run (attach T x) T) (count T) true := by
  apply Key.preserved (Key.opens (line T) T (count T) true)
  intro i hi
  apply agreement T h g
  change i<pin T at hi
  unfold front home cut
  omega

end Rule30.Cable.Oscillator
