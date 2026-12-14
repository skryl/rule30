import Rule30.CompassEast

/-!
One bit of the old counter can travel arbitrarily far right.
Three adjacent rays remain on stock until the chosen tick.
At that tick the rightmost ray is the positive-count flag.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Relay
open Ruler

def tick (k : Nat) := 71+10*k
def ray (k : Nat) : Int := -78-9*k
def site (k : Nat) : Int := k-6

def positive (c : Nat) := decide (c≠0)

variable {x : Row} {c k : Nat}

private theorem near (h : Compass.Record 0 x) (k : Nat) :
    Lane .right (frame (loadRow x) (tick k)) (tick k) (ray k-1) ∧
    Clean (loadRow x) 0 (tick k) (ray k+1) := by
  have e := launch (Record.entry h (b:=false) rfl)
  change Lane .right (frame (loadRow x) 61) 61 (-70) ∧ Clean (loadRow x) 0 61 (-70) at e
  have q := (e.1.right (k+1)).1
  have v := Wake.Write.advance e.1 (k+1)
  rw [←add,show 61+10*(k+1)=tick k by unfold tick;omega,
    show (-70:Int)-9*↑(k+1:Nat)=ray k-1 by unfold ray;omega] at q
  have u := e.2.join v (by omega)
  rw [show 61+10*(k+1)=tick k by unfold tick;omega,
      show (-70:Int)-9*↑(k+1:Nat)+2=ray k+1 by unfold ray;omega] at u
  exact ⟨q,u⟩

private theorem far (h : Compass.Record c x) (pos : c≠0) (k : Nat) :
    Clean (loadRow x) 0 (40+10*(k+4)) (ray k+1) := by
  have e := launch (Record.entry h (b:=true) (decide_eq_true pos))
  change Lane .right (frame (loadRow x) 40) 40 (-41) ∧ Clean (loadRow x) 0 40 (-41) at e
  have q := e.2.join (e.1.right (k+4)).2 (by omega)
  rw [show (-41:Int)-9*↑(k+4:Nat)=ray k+1 by unfold ray;omega] at q
  exact q

theorem clear (h : Compass.Record c x) (k t : Nat) (lt : t<tick k)
    (j : Int) (lo : j≤ray k+2) : frame (loadRow x) t j=stock t j := by
  by_cases z : c=0
  · subst c
    simpa only [Nat.zero_add] using (near h k).2 _ lt j (by omega)
  simpa only [Nat.zero_add] using far h z k t (by unfold tick at lt;omega) j (by omega)

theorem edge (h : Compass.Record c x) (k : Nat) :
    frame (loadRow x) (tick k) (ray k)=false ∧
    frame (loadRow x) (tick k) (ray k+1)=false ∧
    frame (loadRow x) (tick k) (ray k+2)=positive c := by
  by_cases z : c=0
  · subst c
    have e := (near h k).1.2.1.1
    have f := e 1 (by decide)
    have g := e 2 (by decide)
    have r := e 3 (by decide)
    rw [show ray k-1+↑(1:Nat)=ray k by omega] at f
    rw [show ray k-1+↑(2:Nat)=ray k+1 by omega] at g
    rw [show ray k-1+↑(3:Nat)=ray k+2 by omega] at r
    exact ⟨f,g,r⟩
  have v := far h z k (tick k) (by unfold tick;omega)
  rw [v _ (by omega),v _ (by omega),v _ (by omega),positive,decide_eq_true z,
    Nat.zero_add,stock,stock,stock]
  unfold tick ray
  rw [bit.same (j:=91) (by omega),bit.same (i:=95+(-78-9*↑k+1)+11*↑(71+10*k:Nat)) (j:=92) (by omega),bit.same (i:=95+(-78-9*↑k+2)+11*↑(71+10*k:Nat)) (j:=93) (by omega)]
  decide

theorem deliver (h : Compass.Record c x) (k : Nat) :
    run (loadRow x) (tick k+1) (site k)=positive c := by
  obtain ⟨a,b,d⟩ := edge h k
  have v := Rotor.tick (frame (loadRow x) (tick k)) (ray k)
  rw [←add,a,b,d,Bool.false_or,Bool.false_xor,frame,
    show ray k+↑(tick k+1:Nat)=site k by unfold ray tick site;omega] at v
  exact v

end Rule30.Rotor.Front.Pair.Compass.Port.Relay
