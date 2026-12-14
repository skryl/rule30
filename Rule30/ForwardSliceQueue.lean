import Rule30.ForwardSliceRoute
import Rule30.ForwardQueue

/-!
On the original Queue encoding a single absolute site suffices for
the transversal. At the right edge there is no initialization data.
At site zero the only extra bits are the fixed positive part of the
program header at tick one. The stream phases of the input tape
do not enter the decoder.
-/
namespace Rule30.ForwardSlice
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (code panel data stop)
open Pulse (Word)
open CTS (Program)

def edge (p : Program) := (data p).length+1

def origin (p : Program) (y : Lane) : Data :=
  fun k => if k<edge p then
    (0,frame (panel p).e.seed 1 (stop p-k))
  else (k-edge p,y (k-edge p))

theorem terminal (p : Program) : stop p=↑(edge p) := by simp [stop,edge]

theorem padded (p : Program) (w : Word) : blank ((code p).row w) (stop p) := by
  rw [Queue.encoded]
  exact fun i e => Queue.outside p w i (.inr e)

theorem header (p : Program) (w : Word) (i : Int) (h : 0<i) :
    (code p).row w i=frame (panel p).e.seed 1 i := by
  have u := ForwardQueue.clearance p 0
  have e := (panel p).periodic 0 0 (Queue.launch 0 w) i (by omega)
  rw [Nat.pow_zero,Nat.one_mul,Nat.zero_add,(panel p).fromSeed 0,
    Nat.mul_zero,Nat.zero_add] at e
  rw [ForwardQueue.encoded,e]

theorem initialized (p : Program) (w : Word) :
    covers (origin p (column ((code p).row w) 0)) ((code p).row w) (stop p) := by
  intro k
  unfold origin
  split
  · rename_i z
    rw [ray,Ruler.origin]
    exact (header p w _ (by rw [terminal];omega)).symm
  rename_i z
  simp only [column,ray,frame,terminal,
    show ↑(edge p)-(k:Int)+↑(k-edge p:Nat)=0 by omega]

theorem reconstruct (p : Program) (w : Word) (t : Nat) :
    project (stop p) (origin p (column ((code p).row w) 0)) t=
      frame ((code p).row w) t :=
  diagram (padded p w) (initialized p w) t

/-- Every cell on every ray down to −n, at any time, is determined
by a prefix ending at tick n. Conversely agreement of that band at
just one time forces agreement of the entire prefix. -/
theorem amount (p : Program) (w v : Word) (n u : Nat) :
    (∀ t≤n, run ((code p).row w) t 0=run ((code p).row v) t 0) ↔
      ∀ i≥-(n:Int), frame ((code p).row w) u i=frame ((code p).row v) u i := by
  constructor
  · intro h i hi
    rw [←reconstruct,←reconstruct,project,project]
    split
    · rfl
    have e : ∀ k≤(stop p-i).toNat,
        origin p (column ((code p).row w) 0) k=origin p (column ((code p).row v) 0) k := by
      intro k a
      rw [origin,origin]
      split
      · rfl
      exact Prod.ext rfl (h _ (by rw [terminal] at a;omega))
    rw [causal _ e]
  intro h t ht
  exact light_cone (fun i lo _ =>
    (preserved (padded p w) (padded p v) u).mp h i (by omega))

/-- On this pair of inputs the final bit of the prefix above is
necessary at each of the infinitely many indicated depths. -/
theorem sharp (p : Program) (w : Word) (u : Nat) :
    let v := w++[false,true]
    let r := (panel p).tap (3*w.length+2)
    let n := (-r).toNat
    (∀ t<n, run ((code p).row w) t 0=run ((code p).row v) t 0) ∧
    frame ((code p).row w) u r≠frame ((code p).row v) u r := by
  have b := ForwardQueue.extended p w
  have g := ForwardQueue.clearance p (3*w.length+2)
  refine ⟨?_,Ne.symm (Ruler.front b u).1⟩
  intro t h
  exact ((b.after t).2 _ (by omega)).symm

end Rule30.ForwardSlice
