import Rule30.DoubleLiveLadderField

/-!
Append the ten-tick quiet clock after the two original raw trains.
The same finite compiler works for every split. There are no
positive input bits and no encoded transfer dates.
-/
namespace Rule30.Two.Ladder
open Double.Live
open Quick.Decade (clock ground pull pairs rewind span)
open Rotor.Front.Pair.Compass.Four.Signed (tape)

def endTime (i j : Nat) := 64*(3*i+2*j+6)
def line (i j : Nat) : Train := fun t =>
  if t<endTime i j then level (Transfer.first i j) (Transfer.second i j) t
  else clock (t-endTime i j)

def seed (i j : Nat) : Row := fun k => if k≤0 then west (line i j) (-k).toNat 0 else false

theorem seed_left (i j k : Nat) : seed i j (-↑k)=west (line i j) k 0 := by
  rw [seed,if_pos (by omega),show (- -(k:Int)).toNat=k by omega]

private theorem undo (a : Train) (t : Nat) :
    (fun i => west a i t)=pull (fun i => west a i (t+1)) (a t,false) := by
  let y (i : Nat) := west a i (t+1)
  have e (i : Nat) : pairs y (a t,false) (i+1)=(west a (i+1) t,west a i t) := by
    induction i with
    | zero => simp [pairs,Quick.Decade.push,localRule,west,y]
    | succ i ih => rw [pairs,ih];rfl
  funext i
  cases i with
  | zero => rfl
  | succ i => exact congrArg Prod.fst (e i).symm

private theorem ground_step (i t : Nat) : ground t (i+2)=
    (ground (t+1) (i+1) ^^ (ground t (i+1) || ground t i)) := by
  rw [←Quick.Decade.restore t]
  rfl

private theorem after (i j k t : Nat) : west (line i j) k (endTime i j+t)=ground t k := by
  have e (u : Nat) : line i j (endTime i j+u)=clock u := by
    rw [line,if_neg (by omega),Nat.add_sub_cancel_left]
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    match k with
    | 0 => exact e t
    | 1 =>
      rw [west,Nat.add_assoc,e,e,← Quick.Decade.restore t]
      change _=(clock (t+1) ^^ (clock t || false))
      rw [Bool.or_false]
    | k+2 =>
      rw [west,Nat.add_assoc,ih _ (by omega),ih _ (by omega),ih _ (by omega),ground_step]

private theorem unwind (a : Train) (t k : Nat) :
    (fun i => west a i t)=rewind (fun i => west a i (t+k)) (fun u => (a u,false)) t k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [undo a t,rewind,ih (t+1),show t+1+k=t+(k+1) by omega]

theorem west_end (i j u : Nat) :
    west (line i j) (u+span (endTime i j)) 0=ground 0 u := by
  have g := unwind (line i j) 0 (endTime i j)
  have a : ∀ k : Nat, west (line i j) (k+0) (0+endTime i j)=ground 0 k := by
    intro k
    simpa only [Nat.add_zero,Nat.zero_add] using after i j k 0
  exact (congrFun g _).trans (Quick.Decade.fixed (a:=0) a _ _ _ (by unfold endTime;omega) u)

theorem tail (i j : Nat) : Tail (seed i j) (-↑(span (endTime i j))) := by
  constructor
  · intro k h
    obtain ⟨u,rfl⟩ : ∃ u : Nat, k= -↑(span (endTime i j))-↑u :=
      ⟨(-↑(span (endTime i j))-k).toNat,by omega⟩
    rw [wall_at,show -↑(span (endTime i j))-↑u= -↑(u+span (endTime i j):Nat) by omega,
      seed_left,west_end]
  intro k h
  rw [seed,if_neg (by omega)]

def radius (i j : Nat) := span (endTime i j)-1

def encoder : Encoding where
  left := tape
  right := Watched.code.right
  start w := -↑(radius (w.count true) (w.count false))
  data w := pack (line (w.count true) (w.count false)) (radius (w.count true) (w.count false))

def install (i j : Nat) := encoder.row (Transfer.input i j)

private theorem content (r : Nat) (x : Row) (f : Train)
    (a : ∀ j : Nat, x (-↑j)=west f j 0) (e : Tail x (-↑(r+1:Nat))) (k : Int) :
    (if k< -↑r then tape.read (-↑r-k-1).toNat else
      let j := (k- -↑r).toNat
      if h : j<(pack f r).length then (pack f r).get ⟨j,h⟩
      else Watched.code.right.read (j-(pack f r).length))=x k := by
  rw [pack_eq]
  simp only [List.length_ofFn]
  split
  · rename_i h
    rw [e.west _ (by omega),tape.bit]
    exact (wall_at _ _).symm.trans (congrArg (wall _) (by omega))
  split
  · rw [List.get_eq_getElem,List.getElem_ofFn,←a]
    change x (-↑(r-(k- -↑r).toNat:Nat))=x k
    congr 1
    omega
  rw [e.dark k (by omega)]
  simp [Watched.code,Period.read]

private theorem assembled (e : Encoding) (w : List Bool) (r : Nat) (x : Row) (f : Train)
    (a : ∀ j : Nat, x (-↑j)=west f j 0) (t : Tail x (-↑(r+1:Nat)))
    (c : e.left=tape) (z : e.right=Watched.code.right)
    (b : e.start w= -↑r) (p : e.data w=pack f r) : e.row w=x := by
  funext k
  rw [Encoding.row,c,z,b,p]
  exact content r x f a t k

private theorem size (n : Nat) (p : 2≤n) : span n-1+1=span n := by
  unfold span;omega

private theorem west_cut {x : Row} {n : Nat} (p : 2≤n)
    (t : Tail x (-↑(span n))) : Tail x (-↑(span n-1+1:Nat)) := by
  rw [size n p];exact t

theorem compiled (w : List Bool) : encoder.row w=seed (w.count true) (w.count false) :=
  assembled encoder w (radius (w.count true) (w.count false)) _ _ (seed_left _ _)
    (west_cut (n:=endTime (w.count true) (w.count false)) (by unfold endTime;omega)
      (tail _ _)) rfl rfl rfl rfl

theorem encoded (i j : Nat) : install i j=seed i j := by
  rw [install,compiled]
  simp [Transfer.input,List.count_replicate]

end Rule30.Two.Ladder
