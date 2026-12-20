import Rule30.GridRevisitPhaseForkRecord
import Rule30.GridRevisitPhaseDelayLatchTape

/-!
The first requested record consumes the armed pulse, and the earlier
records relay its response. Later requests may be arbitrary. Their
regions cannot change the selected payload or add early disturbances.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork
open HiddenFollow HiddenFollow.Phase HiddenTile
open Pair (Bits replace)
open Bridge (Arrival)
open Ruler (frame)
open Relay (put)
open Delay.Latch (First)

def home (j : Int) (k : Nat) := j+3159+12226*↑k
def query (j : Int) (k : Nat) := home j (k+1)+317
def data (j : Int) (k : Nat) := home j k+5605
def prev (q : Bits) (k : Nat) := if k=0 then false else q (k-1)

def launch (j : Int) (x : Row) (q w : Bits) : Row := fun i =>
  if i<j then x i else if i<j+3159 then (Tile.adapter.slab 4).testBit (i-j).toNat else
    let n := (i-(j+3159)).toNat
    (word (prev q (n/12226)) (w (n/12226))).testBit (n%12226)

def Board (x : Row) (j : Int) (q w : Bits) :=
  Strip x j 3159 (Tile.adapter.slab 4) ∧
    ∀ k, Strip x (home j k) 12226 (word (prev q k) (w k))

variable {x : Row} {j : Int} {q w : Bits} {k t : Nat} {a : Bool}

theorem loaded (j : Int) (x : Row) (q w : Bits) : Board (launch j x q w) j q w := by
  constructor
  · intro i l
    rw [launch,if_neg (by omega),if_pos (by omega),show (j+↑i-j).toNat=i by omega]
  intro k i l
  rw [launch,if_neg (by unfold home;omega),if_neg (by unfold home;omega)]
  dsimp only
  rw [show (home j k+↑i-(j+3159)).toNat/12226=k by unfold home;omega,
    show (home j k+↑i-(j+3159)).toNat%12226=i by unfold home;omega]

theorem west (j : Int) (x : Row) (q w : Bits) (i : Int) (l : i<j) :
    launch j x q w i=x i := if_pos l

theorem east (j : Int) (x : Row) (q w : Bits) (n : Nat)
    (h : ∀i,n≤i → q i=false ∧ w i=false) (r : Int) (l : home j (n+1)≤r) :
    launch j x q w r=(record false).testBit ((r-(j+3159)).toNat%12226) := by
  unfold home at l
  have z : prev q ((r-(j+3159)).toNat/12226)=false := by
    rw [prev,if_neg (by omega)]
    exact (h _ (by omega)).1
  simp only [launch,if_neg (show ¬r<j by omega),if_neg (show ¬r<j+3159 by omega),
    z,(h ((r-(j+3159)).toNat/12226) (by omega)).2,idle]

theorem Board.raw (h : Board x j q w) (k : Nat) :
    x (query j k)=(!q k) ∧ x (data j k)=(!w k) := by
  constructor
  · rw [query,show home j (k+1)+317=home j (k+1)+↑(317:Nat) by omega,
      h.2 _ 317 (by decide),(pins _ _).1]
    simp [prev]
  rw [data,show home j k+5605=home j k+↑(5605:Nat) by omega,h.2 _ 5605 (by decide)]
  exact (pins _ _).2

theorem request (j : Int) (x : Row) (q w : Bits) (k : Nat) (a : Bool) :
    put (launch j x q w) (query j k) (!a)=launch j x (replace q k a) w := by
  funext r
  by_cases l : r<j+3159
  · simp only [put,if_neg (show r≠query j k by unfold query home;omega),launch,if_pos l]
  dsimp only [put,launch,query,home,word]
  simp only [if_neg (show ¬r<j by omega),if_neg l,Cascade.change_bit]
  by_cases e : (r-(j+3159)).toNat%12226=317
  · rw [if_pos e,if_pos e]
    unfold prev replace
    by_cases b : r=j+3159+12226*↑(k+1:Nat)+317
    · rw [if_pos b,if_neg (by omega),if_pos (by omega)]
    rw [if_neg b]
    by_cases c : (r-(j+3159)).toNat/12226=0
    · rw [if_pos c,if_pos c]
    rw [if_neg c,if_neg c,if_neg (by omega)]
  rw [if_neg e,if_neg e,if_neg (by omega)]

theorem Board.through (g : Verified) (h : Board x j q w) (u : ∀i,i<k → q i=false)
    (v : Arrival x (home j k) 4 (out a) t) : Arrival x (j+3159) 4 (out a) (t+9180*k) := by
  induction k generalizing t with
  | zero => simpa [home] using v
  | succ k ih =>
    have m : prev q k=false := by
      cases k with
      | zero => rfl
      | succ k => simpa [prev] using u k (by omega)
    have z := h.2 k
    rw [m,idle] at z
    rw [show home j (k+1)=home j k+12226 by unfold home;omega] at v
    have y := ih (fun i l => u i (by omega)) (carry g z v)
    rwa [show t+9180*(k+1)=t+9180+9180*k by omega]

theorem Board.read (g : Verified) (h : Board x j q w) (a : First q k) :
    Arrival x j 24 (out (w k)) (11826+9180*k+lag (w k)) := by
  have b := h.2 (k+1)
  rw [show prev q (k+1)=true by simpa [prev] using a.1,
    show home j (k+1)=home j k+12226 by unfold home;omega] at b
  have e := h.2 k
  have m : prev q k=false := by
    cases k with
    | zero => rfl
    | succ k => simpa [prev] using a.2 k (by omega)
  rw [m,idle] at e
  have v := adapt g h.1 (h.through g a.2 (select g e (arm b)))
  rwa [show 238+9194+lag (w k)+9180*k+2394=11826+9180*k+lag (w k) by omega] at v

private theorem remote (x : Row) (r : Int) (a : Bool) (t : Nat) (i : Int)
    (l : i+2*↑t<r) : frame (put x r a) t i=frame x t i := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,Ruler.origin,put,if_neg (by omega)]
  | succ t ih => rw [advance,advance,ih i (by omega),ih (i+1) (by omega),ih (i+2) (by omega)]

theorem quiet (g : Verified) (j : Int) (x : Row) (w : Bits) (a : ∀i,q i=false) (t : Nat) :
    Border (frame (launch j x q w) t) j (24+t) := by
  have u : First (replace q t true) t := by
    refine ⟨by simp [replace],fun i l => ?_⟩
    rw [replace,if_neg (by omega),a]
  have z := (loaded j x _ w).read g u
  rw [←request] at z
  obtain ⟨p,f,e⟩ := z.1 t (by omega)
  refine ⟨p,?_,e⟩
  intro i l
  have v := f i l
  rwa [remote _ _ _ _ _ (by unfold query home;omega)] at v

end Rule30.Grid.Revisit.PhaseCounter.Fork
