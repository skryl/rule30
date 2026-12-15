import Rule30.WatchHeadCanalDuplexChain

/-! The same moving ray and release date support a live contact
at any tick up to K. Every remaining stage tests a fresh pair.
The data and all control bits are unconstrained here. -/
namespace Rule30.Cable.Duplex
open Ferry (Below track target)
open Dual.Guard (Pass)
open Center.Reverse (word)
set_option maxRecDepth 4500

def T (K : Nat) := 9*K+1
def ray (K : Nat) := Oscillator.pin (T K)+7*↑K+1
def point (K t : Nat) := ray K+↑t
def lag (t : Nat) := 8*t+1
def tail (K t : Nat) := track (T K) (lag t)
def layout (K t : Nat) (ps : Program) := panel ps (point K t) (tail K t)
def launch (K t : Nat) (ps : Program) (x : Row) :=
  board ps (point K t) (tail K t) x

variable {K t : Nat} {ps : Program} {x : Row}

theorem room (K : Nat) : Rotor.Front.Pair.Compass.Queue.Flare.site 0≤ray K := by
  rw [ray,Oscillator.coordinate];unfold Rotor.Front.Pair.Compass.Queue.Flare.site;omega

theorem ends (h : t+ps.length=K) :
    station (point K t) ps=target (T K) (lag t) := by
  unfold station point ray target lag;omega

theorem timeline (h : t+ps.length=K) : t+(ticks ps+lag t)=T K := by
  unfold T ticks lag;omega

theorem capped (h : t+ps.length=K) : Cap (tail K t) (station (point K t) ps) := by
  rw [ends h,Cap]
  have a : ∀i,target (T K) (lag t)-2≤i → i<target (T K) (lag t) → tail K t i=false := by
    intro i l r
    exact Ferry.clear _ _ i (by unfold lag at *;omega) r
  rw [word,word,a _ (by omega) (by omega),a _ (by omega) (by omega)]
  rfl

theorem transfer (h : t+ps.length=K) (x : Row) :
    Pass (T K) (launch K t ps x) (ticks ps+lag t) (x (point K t) && valid ps) := by
  obtain ⟨u,v⟩ := arrive ps _ _ x (capped h)
  rw [ends h] at u v
  have z := Ferry.released (t:=T K) (r:=lag t) u
  rw [v] at z
  unfold Pass launch
  rw [run_add]
  exact z

theorem pass (h : t+ps.length=K) (a : Below x (layout K t ps) (point K t)) :
    Pass (T K) x (ticks ps+lag t) (x (point K t) && valid ps) := by
  have u : launch K t ps x=x := by
    funext i
    rw [launch,board,join]
    split
    · rename_i l
      exact (a i l).symm
    rfl
  have z := transfer h x
  rwa [u] at z

end Rule30.Cable.Duplex
