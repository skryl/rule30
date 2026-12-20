import Rule30.GridRevisitPhaseForkWakeTable
import Rule30.GridRevisitPhaseForkWakeHalfInput

/-!
Install the same receiver for every computation of the given length.
Only 32 western cells depend on the chosen truth table. The address
comes from the arrival of a real pulse. No count is supplied to the
loader and no clock is sampled to choose a branch during execution.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Table
open HiddenFollow HiddenFollow.Phase HiddenTile
open Pair (Bits)
open Ruler (frame)
open Relay (put)
open Half (time parity source base epoch count)

def connect (x : Row) (j : Int) (p t : Nat) (m : Mask) : Row := fun i =>
  if i<j-3565 then false
  else if i<j-3533 then (state m (back (t+2438))).testBit (i-(j-3565)).toNat
  else if i<j-3261 then (layer (back (t+2438))).testBit (i-(j-3533)).toNat
  else if i<j then (slab false p).testBit (i-(j-3261)).toNat
  else x i

def load (q w f : Bits) (n : Nat) :=
  connect (Xor.machine q w f) (source n) (24+85*n) (base n)
def trial (N : Nat) (d : Bool) :=
  load (Half.request N) (Half.payload N) (Half.operands N d) 269

variable {x y : Row} {j : Int} {p t k : Nat} {m : Mask} {d : Bool} {q : Bits}

theorem west (i : Int) (l : i<j-3565) : connect x j p t m i=false := by
  rw [connect,if_pos l]

theorem east (i : Int) (l : j≤i) : connect x j p t m i=x i := by
  rw [connect,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem local_mask (m m' : Mask) (i : Int) (l : i<j-3565 ∨ j-3533≤i) :
    connect x j p t m i=connect x j p t m' i := by
  rcases l with a|a
  · rw [west i a,west i a]
  simp only [connect,if_neg (show ¬i<j-3565 by omega),if_neg (show ¬i<j-3533 by omega)]

theorem placed (x : Row) (j : Int) (p t : Nat) (m : Mask) :
    Placed (connect x j p t m) j p t m := by
  refine ⟨?_,?_,?_⟩
  · intro i l
    change i<3261 at l
    rw [show width false=3261 by rfl,connect,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_pos (by omega),
      show (j-↑(3261:Nat)+↑i-(j-3261)).toNat=i by omega]
  · intro i l
    rw [connect,if_neg (by omega),if_neg (by omega),if_pos (by omega),
      show (j-3261-272+↑i-(j-3533)).toNat=i by omega]
  intro i l
  rw [connect,if_neg (by omega),if_pos (by omega),
    show (j-3261-272-32+↑i-(j-3565)).toNat=i by omega]

theorem transport (a : Fetch.Signal x j p t d) (e : ∀i,j≤i → y i=x i) :
    Fetch.Signal y j p t d := by
  have v (u : Nat) (i : Int) (l : j≤i) : frame y u i=frame x u i :=
    Ruler.same e u i l
  refine ⟨?_,?_,a.2.2⟩
  · intro r l
    obtain ⟨b,w,g⟩ := a.1 r l
    refine ⟨b,?_,g⟩
    intro i f
    rw [v _ _ (by omega)]
    exact w i f
  intro i l
  rw [v _ _ (by omega)]
  exact a.2.1 i l

theorem connected (a : Fetch.Signal x j p (t+34*k) d) (m : Mask) :
    Armed (frame (connect x j p t m) (t+2438+34*k)) (j-3261) k d m :=
  (placed _ _ _ _ _).arm (transport a east)

def Report (x : Row) (j : Int) (t k : Nat) (d : Bool) (m : Mask) :=
  Strip (frame x (t+34*k)) j 33 0x1e92b8c32 ∧
  frame x (t+34*k) (j+33)=d ∧
  Strip (frame x (t+time k)) (j-272) 20 (code (parity k) d) ∧
  Strip (frame x (t+time k)) (j-272-32) 32 (inlet m (address k)) ∧
  frame x (t+time k+42) (j-272-32)=read m (address k) (parity k) d

theorem report (a : Armed (frame x (t+34*k)) j k d m) : Report x j t k d m := by
  have e : put (frame x (t+34*k)) (j+33) d=frame x (t+34*k) := by
    funext i
    rw [put]
    split
    · subst i;exact a.raw.2.symm
    rfl
  have g := a.write d
  dsimp only at g
  have r : 34*k+(229-start (parity k))=time k := (Half.phase k).2.2
  rw [e,←Ruler.add,←Ruler.add,Nat.add_assoc t,←Nat.add_assoc (t+34*k),
    Nat.add_assoc t,r] at g
  exact ⟨a.raw.1,a.raw.2,g⟩

theorem program (w f : Bits) (h : Delay.Latch.First q k) (n : Nat) (m : Mask) :
    Report (load q w f n m) (source n-3261) (epoch n) (count k w f n) (Half.data k w f n) m :=
  report (connected (Half.computed w f h n) m)

theorem causal (w f : Bits) (h : Delay.Latch.First q k) (n : Nat) (m : Mask) (b : Bool) :
    let c := count k w f n
    let j := source n-3261
    let y := put (frame (load q w f n m) (epoch n+34*c)) (j+33) b
    frame y (229-start (parity c)+42) (j-272-32)=read m (address c) (parity c) b :=
  ((connected (Half.computed w f h n) m).write b).2.2

theorem arbitrary (N : Nat) (d : Bool) (m : Mask) :
    Report (trial N d m) (source 269-3261) (epoch 269) N d m := by
  have a := program (Half.payload N) (Half.operands N d) (Half.first N) 269 m
  rw [(Half.loaded N d).1,(Half.loaded N d).2] at a
  exact a

theorem right (N : Nat) (d : Bool) (m : Mask)
    (i : Int) (l : home 0 (N/270+2)≤i) :
    trial N d m i=(record false).testBit ((i-3159).toNat%12226) := by
  rw [trial,load,east _ (by unfold source;unfold home at l;omega)]
  apply Xor.right _ _ _ (N/270+1) _ _ l
  intro n h
  simp [Half.payload,Half.request,show n≠N/270 by omega]

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Table
