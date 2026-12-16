import Rule30.TrackFlagWalkMatch

/-! Two steps before a winning blank interval, every relevant site
on the western side of the literal program header is high. -/
namespace Rule30.TrackFlag.Walk
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Queue (panel)
open Pulse (Word)
open Glide (Starts)
set_option Elab.async false
set_option maxHeartbeats 2600000

theorem previous {x y : Row} {t : Nat} {r k : Int}
    (g : ∀i,r≤i → frame x (t+1) i=frame y 1 i)
    (h : ∀i,k<i → frame x t i=y i) :
    ∀i,r≤i → frame x t i=y i := by
  have f (m : Nat) : ∀i,r≤i → k-i<↑m → frame x t i=y i := by
    induction m with
    | zero => exact fun i _ u => h _ (by omega)
    | succ m ih =>
      intro i a b
      have z := g i a
      rw [update,show frame y 1 i=localRule (y i) (y (i+1)) (y (i+2)) by
        have := update y 0 i
        rwa [Ruler.origin] at this,ih (i+1) (by omega) (by omega),
        ih (i+2) (by omega) (by omega)] at z
      simpa [localRule] using z
  exact fun i a => f (k-i+1).toNat i a (by omega)

variable {p : CTS.Program} {w : Word} {e : Nat}

theorem age (p : CTS.Program) (e : Nat) : 10<date p e := by
  have := window p e
  omega

theorem seed (g : valid p e) (h : wins p w e) :
    ∀i,ray e-1≤i → frame ((Queue.code p).row w) (date p e-1) i=(panel p).e.seed i := by
  have y := age p e
  apply previous (k:=Queue.stop p)
  · rw [Nat.sub_add_cancel (by omega : 1≤date p e)]
    exact untouched g h
  intro i a
  have k : (panel p).e.seed i=false := HeadSplit.above _ _ _ a
  rw [k,Queue.encoded]
  exact (Pulse.dark (j:=Queue.stop p) (fun k l => Queue.outside p w k (.inr l)) _).2 i a

theorem origin (p : CTS.Program) : (panel p).e.seed 0=true := by
  change HeadSplit.header (Queue.data p).length (Watched.pack (Queue.data p)) 0=true
  rw [HeadSplit.header,if_pos (.inl rfl)]

theorem west (p : CTS.Program) (i : Int) (h : i<0) : (panel p).e.seed i=false := by
  change HeadSplit.header (Queue.data p).length (Watched.pack (Queue.data p)) i=false
  rw [HeadSplit.header,if_neg (by omega),if_neg (by omega)]

theorem filled (a : Starts p) (g : valid p e) (h : wins p w e)
    (r : Int) (lo : ray e-1≤r) (u : r<0) :
    frame ((Queue.code p).row w) (date p e-2) r=true := by
  let x := (Queue.code p).row w
  let t := date p e-2
  have y := age p e
  have f : t+1=date p e-1 := by unfold t;omega
  let n := (-1-r).toNat
  have j : r+↑n= -1 := by unfold n;omega
  have low : ∀i,r≤i → i≤r+↑n → frame x (t+1) i=false := by
    intro i l u
    rw [f,seed g h i (by omega),west _ _ (by omega)]
  have z : ray e≤ -2 := by unfold ray;omega
  have v : frame x (t+1) 0=true := by rw [f,seed g h 0 (by omega),origin]
  have u : frame x (t+1) 1=false := by rw [f,seed g h 1 (by omega)];exact Glide.lead a 0 (by decide)
  cases b : frame x t r with
  | true => rfl
  | false =>
    have c := cover n b low
    have d : frame x t 0=false := c 0 (by omega) (by omega)
    have k : frame x t 1=false := c 1 (by omega) (by omega)
    rw [update,d,show (0:Int)+1=1 by rfl,k] at v
    have m : frame x t 2=true := by simpa [localRule] using v
    rw [update,k,show (1:Int)+1=2 by rfl,m] at u
    contradiction

end Rule30.TrackFlag.Walk
