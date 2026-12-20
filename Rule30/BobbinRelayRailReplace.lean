import Rule30.BobbinRelayRailRecall

/-!
Compare the fresh 36-cell register following a changed historical contact
with the ordinary register from an alternative initial state. The whole
register agrees, even for the two different encodings of state four.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Recall
open RingScan Shadow.Control
set_option Elab.async false

theorem matching {x y : Tape} {j : Nat} {a : State} {f : Program}
    (h : Live x j a f) (g : Live y j a f) (r : Nat) :
    passes x 3 (36*(j+1)+r)=passes y 3 (36*(j+1)+r) := by
  have e : drop (passes x 3) (36*j+36)=drop (passes y 3) (36*j+36) := by
    rw [read,read,h.1.carries,g.1.carries,show drop x (36*j+36)=_ from h.2,
      show drop y (36*j+36)=_ from g.2]
  rw [show 36*(j+1)=36*j+36 by omega]
  exact congrFun e r

theorem shifted {a c : State} {f : Program} {L j : Nat} (h : j<L)
    (eq : redirect (value a f j)=value c f j) :
    Live (passes (flip (passes (seed a f) (3*j)) (36*j+16)) (3*(L-j)))
      L (value c f L) f := by
  have g := (running a f j).switched
  rw [eq] at g
  have e : act (f j) (value c f j)=value c f (j+1) := by
    symm;change update f 0 c (j+1)=_
    rw [update,Nat.zero_add];rfl
  rw [e] at g
  have t := g.many (L-j-1)
  rw [←passes_add,←continuation,show j+1+(L-j-1)=L by omega,
    show 3+3*(L-j-1)=3*(L-j) by omega] at t
  exact t

theorem sameFresh {a c : State} {f : Program} {L j : Nat} (h : j<L)
    (eq : redirect (value a f j)=value c f j) (r : Nat) (hr : r<36) :
    run (change (row (seed a f)) L j) (time (L+1)-atDepth L j) (site (L+1) r) =
      run (row (seed c f)) (time (L+1)) (site (L+1) r) := by
  rw [Rail.single _ _ _ (by omega),site,place _ (Nat.le_of_lt h) _ (by unfold width;omega),
    show 3*(L-j+1)=3*(L-j)+3 by omega,show 3*(L+1)=3*L+3 by omega,
    passes_add _ (3*(L-j)) 3,passes_add (seed c f) (3*L) 3]
  exact matching (shifted h eq) (running c f L) r

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Recall
