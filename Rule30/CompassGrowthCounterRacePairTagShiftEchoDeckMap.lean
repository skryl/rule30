import Rule30.CompassGrowthCounterRacePairTagShiftEchoCode

/-!
At any common time the m+1 payload characteristics have distinct
sites. The raw vector there is a triangular bijection of the
logical data. Future bits can have no influence on an earlier
coordinate. The construction below inverts the vector in order.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Deck
open Payload (port span strip message used)

def row (c m : Nat) (b : Bool) (v : Stream) := Parse.install.row (input c m b v)
def site (n m T j : Nat) := port n m-↑(22*j+1:Nat)+↑T
def vector (n m c T : Nat) (b : Bool) (v : Stream) (j : Nat) :=
  run (row c m b v) T (site n m T j)

variable {n m c i j t T : Nat} {b : Bool} {v w : Stream} {z y : Row} {X : Int}

theorem higher (a : Payload.clear z X) (e : Payload.clear y X)
    (h : ∀u<t, run z u X=run y u X) :
    ∀q>X-↑t,z q=y q := by
  induction t with
  | zero =>
    intro q l
    rw [a q (by omega),e q (by omega)]
  | succ t ih =>
    intro q l
    have g := ih (fun u p => h u (by omega))
    by_cases p : X-↑t<q
    · exact g _ p
    by_cases r : z q=y q
    · exact r
    have d : Rightmost z y q := ⟨r,fun _ k => g _ (by omega)⟩
    have f := (d.after t).1
    rw [show q+↑t=X by omega] at f
    exact (f (h t (by omega))).elim

theorem triangle (a : Payload.clear z X) (e : Payload.clear y X)
    (h : ∀u<t,run z u X=run y u X) (T : Nat) :
    run z T (X-↑t+↑T)=run y T (X-↑t+↑T) ↔ run z t X=run y t X := by
  constructor
  · intro s
    by_cases p : z (X-↑t)=y (X-↑t)
    · apply light_cone
      intro q l _
      by_cases u : q=X-↑t
      · rw [u,p]
      exact higher a e h _ (by omega)
    have d : Rightmost z y (X-↑t) := ⟨p,higher a e h⟩
    exact ((d.after T).1 s).elim
  intro s
  apply light_cone
  intro q l _
  apply higher (t:=t+1) a e _ _ (by omega)
  intro u p
  by_cases k : u=t
  · rw [k,s]
  exact h _ (by omega)

theorem blank (a : room n m c) (b : Bool) (v : Stream) :
    Payload.clear (row c m b v) (port n m) := by
  rw [row,Parse.installed a]
  exact Echo.blank a _ _

theorem glyph (a : room n m c) (p : j≤m) (v : Stream) (b : Bool) :
    run (row c m b v) (22*j+1) (port n m)=v j := by
  rw [row,Parse.installed a,board,Payload.loaded _ _ _ (by unfold Payload.span;omega),
    Payload.strip,decide_eq_true (by unfold Payload.used;omega),if_pos rfl,Payload.message,
    if_neg (by omega),if_pos (by omega),show (22*j+1)/22=j by omega,Parse.bits a b v p]

theorem history (a : room n m c) (p : j≤m) (h : ∀i<j,v i=w i) (b : Bool)
    (q : t<22*j+1) : run (row c m b v) t (port n m)=run (row c m b w) t (port n m) := by
  have d : t<Payload.span m := by unfold Payload.span;omega
  rw [row,row,Parse.installed a,Parse.installed a,board,board,
    Payload.loaded _ _ _ d,Payload.loaded _ _ _ d,Payload.strip,Payload.strip]
  split
  · rw [Payload.message,Payload.message]
    split
    · rfl
    split
    · rw [Parse.bits a b v (by omega),Parse.bits a b w (by omega),h _ (by omega)]
    rfl
  rw [Payload.Parse.data,Payload.Parse.data,(Parse.coordinates a b v).2.1,
    (Parse.coordinates a b w).2.1,if_neg (by omega),if_neg (by omega)]

theorem triangular (a : room n m c) (p : j≤m) (h : ∀i<j,v i=w i) (b : Bool) (T : Nat) :
    vector n m c T b v j=vector n m c T b w j ↔ v j=w j := by
  rw [vector,vector,site,triangle (blank a b v) (blank a b w) (fun _ l => history a p h b l),
    glyph a p,glyph a p]

def toggle (v : Stream) (j : Nat) : Stream := fun i => if i=j then !v i else v i

def assign (n m c T : Nat) (b : Bool) (w : Stream) : Nat → Stream
  | 0 => fun _ => false
  | j+1 =>
    let v := assign n m c T b w j
    if vector n m c T b v j=w j then v else toggle v j

theorem realizes (a : room n m c) (T : Nat) (b : Bool) (w : Stream)
    (l : i≤m+1) (p : j<i) :
    vector n m c T b (assign n m c T b w i) j=w j := by
  induction i generalizing j with
  | zero => omega
  | succ i ih =>
    let u := assign n m c T b w i
    have f : ∀k<j,toggle u i k=u k := by
      intro k h;rw [toggle,if_neg (by omega)]
    have e := triangular a (by omega : j≤m) f b T
    rw [assign]
    split
    · rename_i h
      by_cases g : j=i
      · rw [g];exact h
      exact ih (by omega) (by omega)
    rename_i h
    by_cases g : j=i
    · subst j
      have k : vector n m c T b (toggle u i) i≠vector n m c T b u i :=
        fun r => by have := e.mp r;simp [toggle] at this
      exact (by decide : ∀x y z : Bool,x≠y → y≠z → x=z) _ _ _ k h
    exact (e.mpr (by rw [toggle,if_neg (by omega)])).trans (ih (by omega) (by omega))

theorem unique (a : room n m c) (b : Bool) (T : Nat)
    (h : ∀j≤m,vector n m c T b v j=vector n m c T b w j) (p : i≤m) :
    v i=w i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    exact (triangular a p (fun k l => ih k l (by omega)) b T).mp (h i p)

end Deck

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
