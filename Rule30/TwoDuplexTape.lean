import Rule30.TwoDuplex

/-!
A mixed tape can alternate arbitrarily between two-state gates and
base-four counter digits. Its triangular loader uses only the raw words,
without any calculation of the future states or borrow flags.
-/
namespace Rule30.Two.Duplex
open Ruler Rotor Rotor.Front Rotor.Front.Pair.Compass Rotor.Front.Pair.Compass.DoubleTape.Direction
open Cascade (aim Digit)

def Ready (x : Row) (j : Int) : List Nat → Prop
  | [] => True
  | w::ws => Fits x (j-16) 16 w ∧ Ready (frame x 8) (j-16) ws

def place (j : Int) (w : Nat) : Row := fun k =>
  if j-16≤k ∧ k<j then w.testBit (k-(j-16)).toNat else false

def load (j : Int) : List Nat → Row
  | [] => fun _ => false
  | w::ws => aim (place j w) (load (j-16) ws) (j-16) 8 (16*ws.length)

def seed (j : Int) (ws : List Nat) (b : Bool) : Row := fun k =>
  if k=j then b else if k=j+1 then true else load j ws k

variable {x : Row} {j : Int} {ws : List Nat}

theorem prepared (j : Int) (ws : List Nat) (m : Cascade.Match x (load j ws) j ws.length) :
    Ready x j ws := by
  induction ws generalizing x j with
  | nil => trivial
  | cons w ws ih =>
    rw [List.length_cons,load] at m
    refine ⟨?_,ih _ ?_⟩
    · intro k l
      rw [m _ (by omega) (by omega),aim.outside _ _ _ _ _ _ (by omega),place,
        if_pos (by omega),show (j-16+↑k-(j-16)).toNat=k by omega]
    intro k lo hi
    let z := aim (place j w) (load (j-16) ws) (j-16) 8 (16*ws.length)
    have r : frame x 8 k=frame z 8 k := light_cone (fun _ _ _ => m _ (by omega) (by omega))
    exact r.trans (aim.correct _ _ _ _ _ _ (by omega) hi)

theorem seed.ready (j : Int) (ws : List Nat) (b : Bool) :
    Ready (seed j ws b) j ws ∧ seed j ws b (j+1)=true ∧ seed j ws b j=b := by
  refine ⟨prepared _ _ ?_,?_,if_pos rfl⟩
  · intro k lo hi
    rw [seed,if_neg (by omega),if_neg (by omega)]
  rw [seed,if_neg (by omega),if_pos rfl]

theorem seed.finite (j k : Int) (ws : List Nat) (b : Bool)
    (a : k<j-16*ws.length ∨ j+1<k) : seed j ws b k=false := by
  rw [seed,if_neg (by omega),if_neg (by omega)]
  cases ws with
  | nil => rfl
  | cons w ws =>
    rw [List.length_cons] at a
    rw [load,aim.outside _ _ _ _ _ _ (by omega),place,if_neg (by omega)]

theorem Ready.agree (h : Ready x j ws) (y : Row) (a : ∀ k<j, y k=x k) : Ready y j ws := by
  induction ws generalizing x y j with
  | nil => trivial
  | cons w ws ih =>
    refine ⟨?_,ih h.2 _ ?_⟩
    · intro k l
      rw [a _ (by omega),h.1 _ l]
    exact fun k l => light_cone (fun _ _ _ => a _ (by omega))

theorem Ready.gate {g : Gate} (h : Ready x j (g.word::ws)) (u : x (j+1)=true) :
    At x j g ∧ Ready (frame x 8) (j-16) ws := ⟨⟨h.1,u⟩,h.2⟩

def bank (ds : List Digit) := ds.map Cascade.word

theorem Ready.bank {ds : List Digit} (h : Ready x j (Duplex.bank ds ++ ws)) (u : x (j+1)=true) :
    Cascade.Train x j ds ∧ Ready (frame x (8*ds.length)) (j-16*ds.length) ws ∧
      frame x (8*ds.length) (j-16*ds.length+1)=true := by
  induction ds generalizing x j with
  | nil => simpa [Cascade.Train,Duplex.bank,Ruler.origin] using And.intro h u
  | cons d ds ih =>
    have e : Cascade.Stage x (j-16) d := ⟨h.1,by rwa [show j-16+17=j+1 by omega]⟩
    obtain ⟨t,r,v⟩ := ih h.2 e.run.2.2
    rw [List.length_cons,show 8*(ds.length+1)=8+8*ds.length by omega,add,
      show j-16*↑(ds.length+1:Nat)=j-16-16*ds.length by omega]
    exact ⟨⟨e,t⟩,r,v⟩

end Rule30.Two.Duplex
