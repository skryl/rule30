import Rule30.ClockSelectorLine

/-!
The constant identity packet has moving period 12. A sixteen-cell
word at the start of each packet fixes the first two predecessor
cells even if the exterior is arbitrary. Thus every tick of inverse
preparation consumes at most one more intact packet.
-/
namespace Rule30.ClockSelector.Background
open Quad.Glider.Courier (Below tick cancel)
open Ruler (frame)
open HiddenTile (Strip)

set_option exponentiation.threshold 1024
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def evolve : Nat → Nat
  | 0 => Forward.packet 2
  | t+1 => HiddenTile.tick (2^456 * evolve t + evolve t) % 2^456

def tile (t : Nat) := evolve (t%12)
def sky (t : Nat) : Row := fun i => (tile t).testBit (i%456).toNat

theorem cycle (t : Nat) :
    tile t < 2^456 ∧ HiddenTile.tick (2^456 * tile t + tile t) % 2^456 = tile (t+1) := by
  have f : ∀ i : Fin 12,
      tile i.val < 2^456 ∧
      HiddenTile.tick (2^456 * tile i.val + tile i.val) % 2^456 = tile (i.val+1) := by
    decide +kernel
  have g := f ⟨t%12,by omega⟩
  dsimp only [tile] at g ⊢
  rw [Nat.mod_mod,show (t%12+1)%12=(t+1)%12 by omega] at g
  exact g

theorem whole (t : Nat) (j : Int) (e : j%456=0) :
    Strip (sky t) j 456 (tile t) := by
  intro i hi
  rw [sky,show ((j+↑i)%456).toNat=i by omega]

theorem forward (t : Nat) : frame (sky t) 1 = sky (t+1) := by
  funext k
  let j := k-k%456
  have align : j%456=0 := by unfold j; omega
  have lo : Strip (frame (sky t) 0) (j+456-↑(456:Nat)) 456 (tile t) := by
    rw [Ruler.origin,show j+456-↑(456:Nat)=j by omega]
    exact whole t _ align
  have hi : Strip (frame (sky t) 0) (j+456) 456 (tile t) := by
    rw [Ruler.origin]
    exact whole t _ (by omega)
  have p := HiddenTile.Pace.join lo hi (cycle t).1
  have f := p.next.trim (m:=456) (by decide) (cycle t).2
  rw [show j+456-↑(456:Nat)=j by omega] at f
  let i := (k%456).toNat
  have h : i<456 := by unfold i; omega
  have a := (f i h).trans ((whole (t+1) j align) i h).symm
  rw [show j+↑i=k by unfold i j; omega] at a
  exact a

def recover (a : Nat) : Nat → Bool → Bool → Bool × Bool
  | 0,u,v => (u,v)
  | n+1,u,v => recover a n (localRule (a.testBit n) u v) u

theorem scan {x : Row} {j : Int} {n a : Nat} (h : Strip (frame x 1) j n a) :
    (x j,x (j+1)) = recover a n (x (j+n)) (x (j+n+1)) := by
  induction n with
  | zero => simp [recover]
  | succ n ih =>
    have z := h n (by omega)
    rw [tick] at z
    rw [recover,← z,show j+↑(n+1:Nat)=j+↑n+1 by omega,
      show j+↑n+1+1=j+↑n+2 by omega,cancel]
    exact ih (fun i hi => h i (by omega))

theorem sync (t : Nat) (u v : Bool) :
    recover (tile (t+1)) 16 u v = ((tile t).testBit 0,(tile t).testBit 1) := by
  have h : ∀ i : Fin 12, ∀ a b, recover (tile (i.val+1)) 16 a b =
      ((tile i.val).testBit 0,(tile i.val).testBit 1) := by decide +kernel
  have e := h ⟨t%12,by omega⟩ u v
  dsimp only [tile] at e ⊢
  rw [Nat.mod_mod,show (t%12+1)%12=(t+1)%12 by omega] at e
  exact e

def Tail (x : Row) (p n : Nat) := Below x (sky p) (-456*(n:Int))

theorem previous {x : Row} {p n : Nat} (h : Tail (frame x 1) (p+1) n) :
    Tail x p (n+1) := by
  let j : Int := -456*(↑n+1)
  have a : j%456=0 := by unfold j; omega
  have s : Strip (frame x 1) j 16 (tile (p+1)) := by
    intro i hi
    rw [h _ (by unfold j;omega)]
    exact whole _ j a i (by omega)
  have q := (scan s).trans (sync p _ _)
  have b : (x j,x (j+1)) = (sky p j,sky p (j+1)) := by
    rw [q, sky,sky,a, show (j+1)%456=1 by omega]
    rfl
  have low : Below (frame x 1) (frame (sky p) 1) j := by
    rw [forward]
    exact fun i hi => h i (by unfold j at hi; omega)
  have f := low.back (congrArg Prod.fst b) (congrArg Prod.snd b)
  exact fun i hi => f i (by unfold j;omega)

theorem prior {x : Row} {p n t : Nat} (h : Tail (frame x t) (p+t) n) :
    Tail x p (n+t) := by
  induction t generalizing x p with
  | zero => rw [Ruler.origin] at h; exact h
  | succ t ih =>
    rw [Nat.add_comm t 1,Ruler.add,show p+(1+t)=p+1+t by omega] at h
    exact previous (ih (p:=p+1) h)

end Rule30.ClockSelector.Background
