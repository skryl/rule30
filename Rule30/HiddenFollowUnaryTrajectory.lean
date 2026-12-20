import Rule30.HiddenFollowUnaryInput

/-!
For a certified instruction family the moving register obeys its
transition rule at all times. The schedule is independent even of
the program, so these readings require no adaptive choice.
-/
namespace Rule30.HiddenFollow.Phase.Unary
open HiddenTile
open Ruler (frame)

def time (n : Nat) := 1909+3742*n
def site (n : Nat) : Int := -503-1241*↑n
def skip (v : Program) (n : Nat) : Program := fun i => v (n+i)
def eval (v : Program) (d : Bool) : Nat → Bool
  | 0 => d
  | n+1 => (v n).apply (eval v d n)

variable {x : Row} {d : Bool} {j : Int} {v : Program} {t : Nat}

theorem Live.travel (h : Live x j d v) (ok : Certified) (n : Nat) :
    Live (frame x (3742*n)) (j-4983*↑n) (eval v d n) (skip v n) := by
  induction n with
  | zero =>
    have e : skip v 0=v := by funext i;simp [skip]
    simpa [e,eval,Ruler.origin]
  | succ n ih =>
    have k : tail (skip v n)=skip v (n+1) := by
      funext i
      rw [tail,skip,skip,show n+(i+1)=n+1+i by omega]
    have z := ih.next ok
    rw [←Ruler.add,k,show skip v n 0=v n by rfl] at z
    rw [eval,show 3742*(n+1)=3742*n+3742 by omega,
      show j-4983*↑(n+1:Nat)=j-4983*↑n-4983 by omega]
    exact z

theorem Live.physical (h : Live (frame x t) j d v) :
    Live (run x t) (j+↑t) d v := by
  have e : Fir.view (frame x t) j=Fir.view (run x t) (j+↑t) := by
    funext i
    rw [Fir.view,frame,Fir.view,show j+↑t+i=j+i+↑t by omega]
  refine ⟨?_,fun n => ⟨?_,?_⟩⟩
  · obtain ⟨s,u⟩ := h.1
    rw [e] at u
    exact ⟨s,u⟩
  · intro i l
    rw [show j+↑t-4983*↑n-3789+↑i=j-4983*↑n-3789+↑i+↑t by omega]
    exact (h.2 n).1 i l
  intro i l
  rw [show j+↑t-4983*↑n-3789-1194+↑i=j-4983*↑n-3789-1194+↑i+↑t by omega]
  exact (h.2 n).2 i l

theorem Live.raw (h : Live x (j-519) d v) : x j=d := by
  simpa using h.1.raw

theorem boot (a b c : Bool) (v : Program) :
    Live (frame (load a b c v) 1909) (-2931) (!((a || b) && c)) v := by
  obtain ⟨h,r⟩ := loaded a b c v
  obtain ⟨g,z,f⟩ := Bridge.launch h
  have y := ((r.wait g).rephase f).sample z
  have w : ∀ e : Bool, 1409+12*e.toNat+(Tap.start (Bridge.enter e)+1)=1909 := by decide
  have k : ∀ e, Tap.value (Bridge.enter e)=(!e) := by decide
  rw [←Ruler.add,w,k] at y
  exact y

theorem Certified.register (ok : Certified) (a b c : Bool) (v : Program) (n : Nat) :
    Live (run (load a b c v) (time n)) (site n-519)
      (eval v (!((a || b) && c)) n) (skip v n) := by
  have z := (boot a b c v).travel ok n
  rw [←Ruler.add] at z
  have g := z.physical
  rw [show (-2931:Int)-4983*↑n+↑(1909+3742*n:Nat)=site n-519 by unfold site;omega] at g
  exact g

theorem Certified.test (ok : Certified) (a b c d : Bool) (v : Program) (n m : Nat) :
    let x := load a b c v
    let y := Relay.put (run x (time n)) (site n) d
    run y (3742*m) (site (n+m))=eval (skip v n) d m := by
  have z := ((ok.register a b c v n).write d).travel ok m
  have g := z.physical
  rw [show site n-519-4983*↑m+↑(3742*m:Nat)=site (n+m)-519 by unfold site;omega,
    Int.sub_add_cancel] at g
  exact g.raw

end Rule30.HiddenFollow.Phase.Unary
