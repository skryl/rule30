import Rule30.CompassGrowthCounterRead

/-!
Compile all five program labels with arbitrary independent X,Y.
The initial total includes the pending unit when the first
instruction is INC. The extra INC has a separate entry launch
for starts with unrestricted Y.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter
open Ruler (frame)
open Two (Config)
open Pulse (Word)

def layout (n : Nat) : Track where
  d := Growth.layout (2*n)
  n := n
  room := by
    have a := Growth.total (2*n)
    unfold Deck.total at a
    omega

def mass (s : Config PC) :=
  s.x+s.y+match s.pc with
    | .testX | .testY => 0
    | _ => 1

def Track.opening (q : Track) (s : Config PC) :=
  let a := q.start 0
  match s.pc with
  | .testX => Slot.move 0 true (a+2*s.y)
  | .putY => Slot.move 0 true (a+2*s.y+1)
  | .testY => Slot.move 0 false (a+2*s.x)
  | .putX => Slot.move 0 false (a+2*s.x+1)
  | .grow => Slot.boot (a+2*s.y)

def initial (s : Config PC) := (layout (mass s)).opening s

theorem Track.installedAt (q : Track) (s : Config PC) (e : q.n=mass s) :
    let p := q.opening s
    q.Valid p ∧ q.report p=s ∧ p.index=0 := by
  have h := q.size 0
  rcases s with ⟨pc,x,y⟩
  cases pc <;> simp [mass,Track.opening,Track.Valid,Track.report,Slot.index,Nat.add_sub_cancel_left] at e ⊢ <;>
    omega

theorem installed (s : Config PC) :
    let q := layout (mass s)
    let p := initial s
    q.Valid p ∧ q.report p=s ∧ p.index=0 :=
  (layout (mass s)).installedAt s rfl

def mount (n : Nat) (p : Slot) := PhaseReader.atSite ((layout n).row p) (-(n:Int))

theorem moved (n : Nat) (p : Slot) (t : Nat) :
    frame (mount n p) t=PhaseReader.atSite (frame ((layout n).row p) t) (-(n:Int)) := by
  funext j
  rw [frame,mount,PhaseReader.shift,PhaseReader.atSite,frame,Int.add_assoc]

theorem extent (n : Nat) (p : Slot) :
    let t := (layout n).time p
    let x := mount n p
    x (↑n-2*↑t)=true ∧ x n=true ∧
      ∀ i : Int, i<↑n-2*↑t ∨ ↑n<i → x i=false := by
  let t := (layout n).time p
  have a := Center.single.after t
  have b := Pulse.dark (x:=Rule30.Counter.one) (j:=0)
    (fun i hi => by simp [Rule30.Counter.one,show i≠0 by omega]) t
  change mount n p (↑n-2*↑t)=true ∧ mount n p n=true ∧ _
  have f (i : Int) : mount n p i=frame Rule30.Counter.one t (-↑n+i) := rfl
  refine ⟨?_,?_,?_⟩
  · rw [f,frame,show -(n:Int)+(↑n-2*↑t)+↑t=0-↑t by omega]
    exact a.1
  · rw [f,show -(n:Int)+n=0 by omega,b.1];exact Center.single.1
  intro i e
  rw [f]
  rcases e with l|h
  · rw [frame];exact a.2 _ (by omega)
  exact b.2 _ (by omega)

def tag : PC → Word
  | .testX => [false,false,false]
  | .putY => [true,false,false]
  | .testY => [false,true,false]
  | .putX => [true,true,false]
  | .grow => [false,false,true]

def label : Word → PC
  | [true,false,false] => .putY
  | [false,true,false] => .testY
  | [true,true,false] => .putX
  | [false,false,true] => .grow
  | _ => .testX

def input (s : Config PC) := tag s.pc ++ Growth.input s.x s.y
def parse (u : Word) : Config PC :=
  let p := Growth.operands (u.drop 3)
  ⟨label (u.take 3),p.1,p.2⟩

theorem parsed (s : Config PC) : parse (input s)=s := by
  have a : Growth.operands (Growth.input s.x s.y)=(s.x,s.y) := by
    simp [Growth.operands,Growth.input,Pulse.parsed,Tally.digits_eq]
  rcases s with ⟨pc,x,y⟩
  cases pc <;> simp [parse,input,tag,label,a]

def seed (s : Config PC) := mount (mass s) (initial s)
def left (s : Config PC) : Int := ↑(mass s)-2*↑((layout (mass s)).time (initial s))
def patch (s : Config PC) := List.ofFn fun k : Fin (↑(mass s)+1-left s).toNat =>
  seed s (left s+↑k.val)

def code : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start u := left (parse u)
  data u := patch (parse u)

theorem prepare (s : Config PC) : code.row (input s)=seed s := by
  have outside : ∀ j, j<left s ∨ ↑(mass s)<j → seed s j=false :=
    (extent (mass s) (initial s)).2.2
  funext j
  rw [Encoding.row]
  simp only [code,parsed]
  split
  · rename_i h
    rw [outside _ (.inl h)];simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,parsed,List.get_eq_getElem,List.getElem_ofFn]
    rw [show left s+↑(j-left s).toNat=j by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [outside _ (.inr (by omega))]
  simp [Watched.code,Period.read]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter
