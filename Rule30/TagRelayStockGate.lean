import Rule30.TagRelayStockEdit

/-! Two independent physical interfaces to the mixed stock compiler.
The first sets a whole-word admission at 3379. The second writes one
fresh bit behind the two waiting bits, at 1184. -/
namespace Rule30.TagRelay.Stock
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Fir (view)

def splice (p : Script) (i : Value) (k : Nat) (j : Value) (m : Nat) :=
  if m≤k then value p i m else state (maps p) (k+1) j (m-(k+1))

variable {x y : Row} {i j a : Value} {p : Script} {o : Toggle.Op}
  {n k t : Nat} {v : Bool}

theorem splice.old (p : Script) (i : Value) (k : Nat) (j : Value)
    (m : Nat) (l : m≤k) : splice p i k j m=value p i m := if_pos l

theorem splice.later (p : Script) (i : Value) (k : Nat) (j : Value) (d : Nat) :
    splice p i k j (k+1+d)=state (maps p) (k+1) j d := by
  rw [splice,if_neg (by omega),Nat.add_sub_cancel_left]

theorem splice.now (p : Script) (i : Value) (k : Nat) (j : Value) :
    splice p i k j (k+1)=j := by rw [splice,if_neg (by omega),Nat.sub_self,state]

theorem splice.future (p : Script) (i : Value) (k : Nat) (j : Value)
    (m : Nat) (l : k+1≤m) :
    splice p i k j (m+1)=(p m).step (splice p i k j m) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_assoc (k+1),later,later,state]
  rfl

theorem Ready.permit (g : Ready x p n 0 i) (l : k<n) (r : p k=.permit a) :
    Permit.Round (Home.orbit x k) (value p i k) a (tape p n (k+1)) := by
  have h := (g.atTurn (Nat.le_of_lt l)).round l
  rw [r] at h
  exact h

theorem Ready.toggle (g : Ready x p n 0 i) (l : k<n) (r : p k=.toggle o) :
    Toggle.Round (Home.orbit x k) (value p i k) o (tape p n (k+1)) := by
  have h := (g.atTurn (Nat.le_of_lt l)).round l
  rw [r] at h
  exact h

theorem Ready.changedPermit (g : Ready x p n 0 i) (l : k<n) (r : p k=.permit a) (v : Bool) :
    Change x p n i k 62231 (Permit.change x k v)
      (splice p i k (Permit.write a (value p i k) v)) := by
  have h := g.permit l r
  refine ⟨g,l,by decide,splice.old _ _ _ _,fun m z _ => splice.future _ _ _ _ m z,?_,?_⟩
  · rw [splice.now,Permit.change,Permit.date,run_add]
    exact h.force v
  intro t b
  have q := h.contact.load v
  have e : Hub.replace (Permit.mouth (Home.orbit x k)) 7 v=
      view (Permit.change x k v) 3372 := by
    funext m
    rw [Hub.replace,Permit.mouth,view,view,Permit.change,Hub.replace,Permit.date,run_add]
    simp only [show (3372:Int)+m=3379 ↔ m=7 by omega]
    rfl
  rw [e] at q
  rw [run_add x]
  exact Permit.Contact.same q h.contact b

def latch (x : Row) (k : Nat) (v : Bool) := Hub.replace (run x (period*k+66987)) 1184 v
def pin (x : Row) (k : Nat) := run x (period*k+66987) 1184

theorem one (x : Row) (k : Nat) (m : Int) :
    latch x k (!pin x k) m≠run x (period*k+66987) m ↔ m=1184 := by
  by_cases b : m=1184 <;> simp [latch,Hub.replace,pin,b]

theorem Ready.observed (g : Ready x p n 0 i) (l : k<n) (r : p k=.toggle o) :
    pin x k=o (value p i k) := by rw [pin,run_add];exact (g.toggle l r).pin

theorem Ready.changedToggle (g : Ready x p n 0 i) (l : k<n) (r : p k=.toggle o) (v : Bool) :
    Change x p n i k 66987 (latch x k v)
      (splice p i k (Hub.shift (value p i k) v)) := by
  have h := g.toggle l r
  refine ⟨g,l,by decide,splice.old _ _ _ _,fun m z _ => splice.future _ _ _ _ m z,?_,?_⟩
  · rw [splice.now,latch,run_add]
    exact h.write v
  intro t b
  by_cases a : t≤93
  · apply light_cone
    intro m _ w
    rw [latch,Hub.replace,if_neg (by unfold sensor at w;omega)]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 93≤t by omega)
  change 93+u≤2550 at b
  have w := behind Toggle.afterGate (y:=tape p n (k+1)) (h.landing v) h.landed
    (t:=u) (j:= -1984) (by rw [Toggle.afterCost];omega) (by rw [Toggle.afterCost];decide)
  rw [Fir.view_run,Fir.view_run,view,view] at w
  rw [latch,run_add x,run_add,run_add (run _ _),←run_add (run x (period*k)) 66987]
  exact w

end Rule30.TagRelay.Stock
