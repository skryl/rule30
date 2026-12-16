import Rule30.QueueVetoSwimPoint

/-! Keep a proof-only key that agrees with the startup key on
the entire first payload. Each later write may attach completely
different mask bits and therefore change the actual schedule. -/
namespace Rule30.QueueVeto.Swim
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Surf

def Saved (a b : Bool) (w : Word) (j k : Nat) :=
  extent w≤k+(tape a b w k).length ∧
    ∃M : Key,record a b w j k=Needle.book M k (tape a b w k) ∧
      ∀i<extent w,M i=aux a b w 0 i

variable (a b : Bool) (w : Word) (j : Nat)

theorem loadedAtFour (h : answer a b=false) : Saved a b w j 4 := by
  constructor
  · rw [fourth _ _ _ h,extent,app,List.length_cons,List.length_cons];omega
  refine ⟨aux a b w 0,?_,fun _ _ => rfl⟩
  rw [unchanged _ _ _ _ h 4 (by decide),alignedWalk]
  exact reference a b w _ (fun i _ => live a b w h i)

theorem original {k : Nat} (h : answer a b=false) (s : Saved a b w j k)
    (lo : 4≤k) (hi : k<extent w) :
    scene a b w (record a b w j k).date k=(tape a b w k).head?.getD false := by
  obtain ⟨_,M,e,f⟩ := s
  obtain ⟨b',u,v⟩ := List.exists_cons_of_ne_nil (live a b w h k)
  rw [e,v,large _ _ _ (by omega)]
  exact reveal _ _ k b' u (counts a b w _) (f k hi)

theorem advance {k : Nat} (h : answer a b=false) (s : Saved a b w j k)
    (lo : 4≤k) (hi : k<slot j) (e : slot j<extent w) : Saved a b w j (k+1) := by
  have g : head a b w j k=(tape a b w k).head?.getD false := by
    rw [head,Needle.head,after _ _ _ _ (by omega) hi]
    exact original a b w j h s lo (by omega)
  obtain ⟨l,M,r,f⟩ := s
  obtain ⟨d,u,v⟩ := List.exists_cons_of_ne_nil (live a b w h k)
  let n := k+(d::u).length
  let y := Veil.issue (program a b w) k d
  let B := extend M (view a b w j (Needle.due k (n+y.length))) n
  rw [v] at l r
  rw [head,r,v] at g
  have bound : extent w≤n := l
  unfold Saved
  rw [show tape a b w (k+1)=u++y from Veil.update (program a b w) [true] k d u v]
  refine ⟨?_,B,?_,?_⟩
  · rw [List.length_append]
    rw [List.length_cons] at l
    omega
  · change Needle.advance (program a b w) (view a b w j) k (record a b w j k)=_
    rw [r]
    exact replaceMasks _ _ _ _ d u g
  intro i m
  rw [show B i=M i from if_pos (by omega),f i m]

theorem reached (h : answer a b=false) (e : slot j<extent w)
    (k : Nat) (l : 4≤k) (r : k≤slot j) : Saved a b w j k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases g : k+1=4
    · rw [g];exact loadedAtFour a b w j h
    exact advance a b w j h (ih (by omega) (by omega)) (by omega) (by omega) e

theorem margin {k : Nat} (s : Saved a b w j k) (l : 4≤k) :
    writeTime w+2^(extent w)≤(record a b w j k).date := by
  obtain ⟨d,M,r,_⟩ := s
  rw [r]
  exact delay _ _ _ _ l d

end Rule30.QueueVeto.Swim
