import Rule30.CompassGrowthChoiceWalk

/-!
Preserve arbitrary initial amounts separately, even when their sum
has moved entirely into one register. A self-delimiting pair of
binary amounts lies inside the launch header. The compiler only
searches for the first tap large enough for their sum.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Choice
open HeadSplit (bare header)
open HeadContact (Train)
open Ruler (frame add)
open Pulse (Word)

def source (data : Word) := bare data.length (Watched.pack data)
def size (data : Word) (i : Nat) := ((source data).distance i-3)/2

def trial (data : Word) (n : Nat) : Nat → Nat
  | 0 => 4
  | k+1 =>
    let i := trial data n k
    if n≤size data i then i else k+5

def index (data : Word) (n : Nat) := trial data n (2*n)

theorem search (data : Word) (n k : Nat) :
    4≤trial data n k ∧ (n≤size data (trial data n k) ∨ trial data n k=k+4) := by
  induction k with
  | zero => simp [trial]
  | succ k ih =>
    simp only [trial]
    split
    · exact ⟨ih.1,Or.inl (by assumption)⟩
    exact ⟨by omega,Or.inr (by omega)⟩

theorem enough (data : Word) (n : Nat) : 4≤index data n ∧ n≤size data (index data n) := by
  obtain ⟨a,b⟩ := search data n (2*n)
  refine ⟨a,b.elim id ?_⟩
  intro e
  have t := ((source data).bounds (index data n)).1
  change index data n=2*n+4 at e
  unfold size
  omega

def board (data : Word) (n : Nat) : Tally.Board where
  e := source data
  i := index data n
  room := Nat.le_trans (Nat.succ_le_succ (enough data n).1) ((source data).bounds _).1

def layout (x y : Nat) : Deck where
  tape := board (input x y) (x+y)
  pad := size (input x y) (index (input x y) (x+y))-(x+y)
  room := Nat.sub_le _ _

theorem total (x y : Nat) : (layout x y).total 0=x+y := by
  have a := (enough (input x y) (x+y)).2
  let b := size (input x y) (index (input x y) (x+y))
  change b-(b-(x+y))=x+y
  unfold b
  omega

theorem installed (x y : Nat) :
    let d := layout x y
    Valid d (opening d y) ∧ report d (opening d y)=(0,true,x,y) := by
  let d := layout x y
  have h : d.finish 0=d.start+(x+y) := (d.fixed 0).trans (by rw [total])
  change Valid d (opening d y) ∧ report d (opening d y)=_
  simp [Valid,opening,Visit.control,report,Visit.point,Deck.report,Deck.x,Deck.y,h]
  omega

def initial (x y : Nat) := opening (layout x y) y
def seed (x y : Nat) := row (layout x y) (initial x y)
def left (x y : Nat) : Int := -2*↑(time (layout x y) (initial x y))
def right (x y : Nat) : Int := ↑(input x y).length+1

theorem extent (x y : Nat) (v : Visit) :
    let t := time (layout x y) v
    let z := row (layout x y) v
    z (-2*↑t)=true ∧ z (right x y)=true ∧
      ∀ i, i< -2*(t:Int) ∨ right x y<i → z i=false := by
  let e := source (input x y)
  let t := time (layout x y) v
  have a := e.start.after t
  have hi : ∀ i>right x y, e.seed i=false := HeadSplit.above _ _
  have b := Pulse.dark hi t
  have u : e.seed (right x y)=true := by simp [e,source,bare,header,right]
  have o : e.site=0 := rfl
  change frame e.seed t (-2*↑t)=true ∧ frame e.seed t (right x y)=true ∧
    ∀ i, i< -2*(t:Int) ∨ right x y<i → frame e.seed t i=false
  refine ⟨?_,b.1.trans u,?_⟩
  · rw [frame,show -2*↑t+↑t=e.site-↑t by omega];exact a.1
  intro i l
  rcases l with h|h
  · rw [frame];exact a.2 _ (by omega)
  exact b.2 i h

def patch (x y : Nat) := List.ofFn fun k : Fin (right x y+1-left x y).toNat =>
  seed x y (left x y+↑k.val)

def code : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start u := left (operands u).1 (operands u).2
  data u := patch (operands u).1 (operands u).2

theorem parsed (x y : Nat) : operands (input x y)=(x,y) := by
  simp [operands,input,Pulse.parsed,Tally.digits_eq]

theorem prepare (x y : Nat) : code.row (input x y)=seed x y := by
  have outside : ∀ j, j<left x y ∨ right x y<j → seed x y j=false :=
    (extent x y (initial x y)).2.2
  funext j
  rw [Encoding.row]
  simp only [code,parsed]
  split
  · rename_i h
    rw [outside _ (.inl h)];simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,parsed,List.get_eq_getElem,List.getElem_ofFn]
    rw [show left x y+↑(j-left x y).toNat=j by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [outside _ (.inr (by omega))]
  simp [Watched.code,Period.read]

end Rule30.Rotor.Front.Pair.Compass.Growth.Choice
