import Rule30.TrackSpoolQuadFrame

/-! Local word transfers on a single Rule 30 orbit. A position z
names a right-moving ray. The six-row carry entering a word is a
boundary of the orbit itself. -/
namespace Rule30.TrackSpool.Quad
open HiddenTile.Ivy.Fifo (Word)
open Cross (cross border)
set_option Elab.async false
set_option maxHeartbeats 900000

def Live (x : Row) (s : Nat) (z : Int) (q : Q) (w : Word) :=
  border x s z 6=code q ∧ Cross.view x (s+6) z w.length=w
def along (z : Int) (r j : Nat) := z-↑(pitch r*j)
def lower (z : Int) (r : Nat) := z-↑(pitch r)
def unitAt (z : Int) (j : Nat) := z-↑(304*j)
def pairAt (z : Int) (j : Nat) := z-↑(76*j)

variable {x : Row} {z : Int} {s r m n i : Nat} {w P u v : Word}
  {p b : Bool} {q a : Q}

theorem head (g : Live x s z q (u++v)) : Live x s z q u := by
  have h := g.2
  rw [List.length_append,Cross.collect] at h
  exact ⟨g.1,(List.append_inj h (Cross.length _ _ _ _)).1⟩

theorem jump (g : Live x s z q (u++v)) (k : (cross (code q) u).1=code a) :
    Live x s (z-↑u.length) a v := by
  have t := g.2
  rw [List.length_append,Cross.collect] at t
  obtain ⟨f,h⟩ := List.append_inj t (Cross.length _ _ _ _)
  have e := Cross.block x s z 6 u.length
  rw [g.1,f] at e
  exact ⟨(congrArg Prod.fst e).symm.trans k,h⟩

theorem peek (g : Live x s z q u) (l : i<u.length) :
    (cross (code q) u).2[i]?=some (Cross.raw x s (z-↑i)) := by
  have e := Cross.block x s z 6 u.length
  rw [g.1,g.2] at e
  rw [e];exact Cross.look _ _ _ _ _ l

theorem near (g : Live x s z q u) (l : i<u.length) :
    (cross ((code q).take 2) u).2[i]?=some (Cross.raw x (s+4) (z-↑i)) := by
  have f : border x (s+4) z 2=(code q).take 2 := by rw [←g.1];rfl
  have e := Cross.block x (s+4) z 2 u.length
  rw [f,show s+4+2=s+6 by omega,g.2] at e
  rw [e];exact Cross.look _ _ _ _ _ l

theorem pad (g : Live x s z q (Cross.fill (tile b) r ++ w)) :
    Live x s (unitAt z r) q w := by
  have h (n : Nat) : (cross (code q) (Cross.fill (tile b) n)).1=code q := by
    induction n with
    | zero => rfl
    | succ n ih => exact combine (neutral q b) ih
  have a := jump g (h r)
  rw [Cross.size,tileWidth] at a
  exact a

theorem panel (g : Live x s z q (Cross.fill (tile b) r ++ w)) (l : i<r) :
    Live x s (unitAt z i) q (tile b) := by
  induction i generalizing r z with
  | zero =>
    cases r with
    | zero => omega
    | succ r =>
      rw [Cross.fill,List.append_assoc] at g
      rw [unitAt,Nat.mul_zero,Int.natCast_zero,Int.sub_zero]
      exact head g
  | succ i ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [Cross.fill,List.append_assoc] at g
      have e := jump g (neutral q b)
      rw [tileWidth] at e
      rw [show unitAt z (i+1)=unitAt (z-↑(304:Nat)) i by
        unfold unitAt;rw [Nat.mul_succ];omega]
      exact ih e (by omega)

theorem blocks (g : Live x s z q (Cross.fill (pair b) n)) (l : i<n) :
    Live x s (pairAt z i) (turn q i) (pair b) := by
  induction i generalizing n q z with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pairAt,Nat.mul_zero,Int.natCast_zero,Int.sub_zero,turn]
      exact head (u:=pair b) (v:=Cross.fill (pair b) n) g
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have e := jump (u:=pair b) (v:=Cross.fill (pair b) n) g (pairNext q b)
      rw [pairWidth] at e
      rw [turn,show pairAt z (i+1)=pairAt (z-↑(76:Nat)) i by
        unfold pairAt;rw [Nat.mul_succ];omega]
      exact ih e (by omega)

theorem down (z : Int) (r j : Nat) : along z r (j+1)=along (lower z r) r j := by
  unfold along lower;rw [Nat.mul_succ];omega

theorem pass (g : Live x s z q (ribbon P p r m (b::w))) :
    Live x s (lower z r) (update P p m q b) (ribbon P p r (m-1) w) := by
  have h := jump (v:=ribbon P p r (m-1) w) g (process P p r m q b)
  rw [layerWidth] at h;exact h

theorem firstLayer (g : Live x s z q (ribbon P p r m (b::w))) :
    Live x s z q (layer P p r m b) :=
  head (v:=ribbon P p r (m-1) w) g

end Rule30.TrackSpool.Quad
