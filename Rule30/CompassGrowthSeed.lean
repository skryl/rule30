import Rule30.CompassGrowthWire

/-!
The compiler uses a single initial 1 as its reference orbit. A
translation places the rightmost occupied ray at the initial total.
Padding allows any split of that total, including an empty sender.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth
open HeadContact (single)
open Ruler (frame)
open Pulse (Word pack parse)
open Four.Signed (digits)

def size (i : Nat) := (single.distance i-3)/2

/-- The first sufficiently large tap, starting at index five.
At most 2n further trials are needed. -/
def trial (n : Nat) : Nat → Nat
  | 0 => 5
  | k+1 =>
    let i := trial n k
    if n≤size i then i else k+6

def index (n : Nat) := trial n (2*n)

theorem search (n k : Nat) :
    5≤trial n k ∧ (n≤size (trial n k) ∨ trial n k=k+5) := by
  induction k with
  | zero => simp [trial]
  | succ k ih =>
    simp only [trial]
    split
    · exact ⟨ih.1,Or.inl (by assumption)⟩
    exact ⟨by omega,Or.inr (by omega)⟩

theorem enough (n : Nat) : 5≤index n ∧ n≤size (index n) := by
  obtain ⟨a,b⟩ := search n (2*n)
  refine ⟨a,b.elim id ?_⟩
  intro e
  have t := (single.bounds (index n)).1
  change index n=2*n+5 at e
  unfold size
  omega

def board (n : Nat) : Tally.Board where
  e := single
  i := index n
  room := Nat.le_trans (enough n).1 (Nat.le_of_lt (single.bounds _).1)

def layout (n : Nat) : Deck where
  tape := board n
  pad := size (index n)-n
  room := Nat.sub_le _ _

def initial (x y : Nat) : Point := ⟨0,true,(layout (x+y)).start+y⟩

theorem total (n : Nat) : (layout n).total 0=n := by
  have := (enough n).2
  change size (index n)-(size (index n)-n)=n
  omega

theorem installed (x y : Nat) :
    let d := layout (x+y)
    let p := initial x y
    d.Valid p ∧ d.report p=(0,true,x,y) := by
  let d := layout (x+y)
  have h : d.finish 0=d.start+(x+y) := (d.fixed 0).trans (by rw [total])
  change d.Valid ⟨0,true,d.start+y⟩ ∧ d.report ⟨0,true,d.start+y⟩=_
  simp [Deck.Valid,Point.control,Deck.report,Deck.x,Deck.y,h]
  omega

def mount (n : Nat) (p : Point) := PhaseReader.atSite ((layout n).row p) (-(n:Int))

theorem moved (n : Nat) (p : Point) (t : Nat) :
    frame (mount n p) t=PhaseReader.atSite (frame ((layout n).row p) t) (-(n:Int)) := by
  funext j
  rw [frame,mount,PhaseReader.shift,PhaseReader.atSite,frame,Int.add_assoc]

theorem extent (n : Nat) (p : Point) :
    let t := (layout n).time p
    let x := mount n p
    x (↑n-2*↑t)=true ∧ x n=true ∧
      ∀ i : Int, i<↑n-2*↑t ∨ ↑n<i → x i=false := by
  let t := (layout n).time p
  have a := Center.single.after t
  have b := Pulse.dark (x:=Counter.one) (j:=0)
    (fun i hi => by simp [Counter.one,show i≠0 by omega]) t
  change mount n p (↑n-2*↑t)=true ∧ mount n p n=true ∧ _
  have f (i : Int) : mount n p i=frame Counter.one t (-↑n+i) := rfl
  refine ⟨?_,?_,?_⟩
  · rw [f,frame,show -(n:Int)+(↑n-2*↑t)+↑t=0-↑t by omega]
    exact a.1
  · rw [f,show -(n:Int)+n=0 by omega,b.1];exact Center.single.1
  intro i e
  rw [f]
  rcases e with l|h
  · rw [frame];exact a.2 _ (by omega)
  exact b.2 _ (by omega)

def input (x y : Nat) := pack (digits x) (digits y)
def operands (u : Word) := (Watched.pack (parse u).1,Watched.pack (parse u).2)

def seed (x y : Nat) := mount (x+y) (initial x y)
def left (x y : Nat) : Int := ↑(x+y:Nat)-2*↑((layout (x+y)).time (initial x y))
def patch (x y : Nat) := List.ofFn fun k : Fin (↑(x+y:Nat)+1-left x y).toNat =>
  seed x y (left x y+↑k.val)

def code : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start u := left (operands u).1 (operands u).2
  data u := patch (operands u).1 (operands u).2

theorem prepare (x y : Nat) : code.row (input x y)=seed x y := by
  have e : operands (input x y)=(x,y) := by
    simp [operands,input,Pulse.parsed,Tally.digits_eq]
  have outside : ∀ j, j<left x y ∨ ↑(x+y:Nat)<j → seed x y j=false :=
    (extent (x+y) (initial x y)).2.2
  funext j
  rw [Encoding.row]
  simp only [code,e]
  split
  · rename_i h
    rw [outside _ (.inl h)];simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,e,List.get_eq_getElem,List.getElem_ofFn]
    rw [show left x y+↑(j-left x y).toNat=j by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [outside _ (.inr (by omega))]
  simp [Watched.code,Period.read]

end Rule30.Rotor.Front.Pair.Compass.Growth
