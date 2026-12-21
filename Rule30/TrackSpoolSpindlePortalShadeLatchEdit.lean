import Rule30.TrackSpoolSpindlePortalShadeLatchOrbit

/-!
Change exactly one of the generated register cells, after any
prefix. Every subsequent command executes on the changed pair.
The finite initial board, the other live bit, the command tape
and the observation sites are left alone.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Latch
variable {x s : Tape} {n i j k t l w d r : Nat} {a b : Bool} {v : Trace}
variable {q : State}
variable {g u : List Op} {swap : Bool} {z : List Bool}
open Grid.Revisit.ClockRail.Machine

def take (q : State) (high : Bool) := if high then q.hi else q.lo
def flip (q : State) (high : Bool) :=
  if high then State.mk q.lo (!q.hi) else State.mk (!q.lo) q.hi
def offset (high : Bool) := if high then 4 else 0

theorem edited {x : Tape} (h : drop (steps x t) n=join q s) (a : Bool) :
    drop (Rec.edited x (n+offset a) t (!take q a)) n=join (flip q a) s := by
  have p (q : State) (a : Bool) (i : Fin 5) :
      (if i.val=offset a then !take q a else q.word.testBit i.val)=
        (flip q a).word.testBit i.val := by
    rcases q with ⟨r,d⟩
    cases r <;> cases d <;> cases a <;> decide +revert +kernel
  rw [Rec.edited,run_eq]
  funext j
  have r := congrFun h j
  rw [drop] at r
  rw [drop,replace,r,join,join,Rec.concat,Rec.concat]
  by_cases y : j<5
  · rw [if_pos y,if_pos y]
    simp only [show n+j=n+offset a ↔ j=offset a by omega]
    exact p q a ⟨j,y⟩
  rw [if_neg y,if_neg y,if_neg (by unfold offset;split <;> omega)]

def location (m : Nat) (g : List Op) (a : Bool) : Int :=
  ↑(date m g)-↑(site m g+offset a:Nat)

def trial (z : List Bool) (swap : Bool) (g u : List Op) (a : Bool) :=
  Rec.trial (board z swap (g++u)) (date z.length g) (location z.length g a)
    (!take (reached z swap g) a)

theorem support (z : List Bool) (swap : Bool) (g u : List Op) (a : Bool) (j : Int) :
    trial z swap g u a j≠Rule30.run (board z swap (g++u)) (date z.length g) j ↔
      j=location z.length g a := by
  rw [trial,Rec.trial]
  by_cases h : j=location z.length g a
  · subst j
    rw [if_pos rfl]
    have e : Rule30.run (board z swap (g++u)) (date z.length g) (location z.length g a)=
        take (reached z swap g) a := by
      cases a
      · exact (actual z swap g u).1
      exact (actual z swap g u).2
    rw [e]
    simp
  rw [if_neg h];simp [h]

def altered (z : List Bool) (swap : Bool) (g u : List Op) (a : Bool) (j : Nat) :=
  Rule30.run (trial z swap g u a) (ticks u) (↑(date z.length (g++u))-↑j)

theorem after (l : j<size z.length (g++u)) (a : Bool) :
    altered z swap g u a j=
      steps (Rec.edited (source z swap (g++u)) (site z.length g+offset a)
        (date z.length g) (!take (reached z swap g) a)) (ticks u) j := by
  have t := (sizeAt z.length g u).2
  let c := crop z swap (g++u)
  let m := site z.length g+offset a
  let b := !take (reached z swap g) a
  have e := Rec.placed c m (date z.length g) b (date z.length (g++u)) j (by omega)
  rw [run_eq,show date z.length (g++u)-date z.length g=ticks u by omega] at e
  refine e.symm.trans (through ?_ _ _ l)
  intro k p
  rw [Rec.edited,Rec.edited,replace,replace,run_eq,run_eq,through (same z swap (g++u)) _ k p]

theorem outcome (z : List Bool) (swap : Bool) (g u : List Op) (a : Bool) :
    let j := site z.length (g++u)
    let v := eval u (flip (reached z swap g) a)
    altered z swap g u a j=v.lo ∧ altered z swap g u a (j+4)=v.hi := by
  have p : 2≤site z.length g := by unfold site;omega
  have e := execute p (edited (visit z swap g u) a)
  rw [show site z.length g+width u=site z.length (g++u) by
    rw [site,site,(splitCode g u (fun _=>false)).2.1,Nat.add_assoc]] at e
  dsimp only
  rw [after (by unfold size;omega),after (by unfold size;omega)]
  exact raw e

end Latch
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
