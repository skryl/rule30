import Rule30.TrackChimeFrostFlightStencilAdjacent

/-! The cell immediately east of the command ray repeats
after two units. At the chosen phase this one raw cell is high
on exactly the empty command, with no reference subtraction. -/
namespace Rule30.TrackChime.Frost.Flight.Stencil
open HiddenTile.Ivy.Fifo (Word)
open Online (At)
set_option Elab.async false
set_option maxHeartbeats 500000

theorem repetition (i t : Nat) :
    east spark i (t+2*unitAt i)=east spark i t := by
  have e := Short.odd singleton (3*i+1) 1 (by decide)
  rw [show singleton.P=1 from rfl,Nat.one_mul,Nat.mul_one,Nat.pow_succ] at e
  have v := Pulse.before e (show t<t+1 by omega)
  change run spark (2^(3*i)*2+t) (offset i+↑(2^(3*i)*2:Nat)+↑(t+1:Nat))=
    run spark t (offset i+↑(t+1:Nat)) at v
  unfold east receiver unitAt
  rw [Nat.mul_comm 2 (2^(3*i)),Nat.add_comm t,Int.natCast_add,
    show offset i+(↑(2^(3*i)*2:Nat)+(t:Int))+1=
      offset i+↑(2^(3*i)*2:Nat)+↑(t+1:Nat) by omega,
    show offset i+↑t+1=offset i+↑(t+1:Nat) by omega]
  exact v

theorem repeats (i t k : Nat) :
    east spark i (t+2*unitAt i*k)=east spark i t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,repetition,ih]

theorem freshEast (i : Nat) :
    east spark i (lead i)=false ∧ east spark i (unitAt i+lead i)=true := by
  have h := (range i).1
  have z : offset i=15-↑(singleton.distance (3*i+1)) := rfl
  constructor
  · unfold east receiver
    exact (edgeSpark.after (lead i)).2 _ (by omega)
  rw [normalized];exact strongLead _

def instant (i n k : Nat) := n+lead i+4*unitAt i*k

theorem eastAt (w : Word) (i n k : Nat) :
    east (seed w) i (instant i n k)=east spark i (age w+n+lead i) := by
  rw [instant,normalized,seed,ray,←Ruler.add,←ray,←normalized,
    show age w+(n+lead i+4*unitAt i*k)=age w+n+lead i+2*unitAt i*(2*k) by
      rw [←Nat.mul_assoc,show 2*unitAt i*2=4*unitAt i by omega];omega,
    repeats]

variable {w u : Word} {i n : Nat} {b : Bool}

theorem singleCell (g : Online.At w i u n) (k : Nat) :
    east (seed w) i (instant i n k)=true ↔ u=[] := by
  rw [eastAt,g,Snap.beginTime]
  cases u with
  | nil => simp [Snap.pack,(freshEast i).2]
  | cons d u =>
    have e : ∃m,1+Snap.pack (d::u)=2*m := by
      rw [Snap.pack]
      cases d
      · exact ⟨3+4*Snap.pack u,by simp [Snap.letter];omega⟩
      exact ⟨2+4*Snap.pack u,by simp [Snap.letter];omega⟩
    obtain ⟨m,y⟩ := e
    rw [y,Nat.mul_right_comm,Nat.add_comm,repeats,(freshEast i).1]
    simp

theorem western (g : Online.At w i (b::u) n) (k : Nat) :
    run (seed w) (instant i n k) (receiver i (instant i n k))=(!b) := by
  have z := bit g (lead i) (range i).2
  change Ruler.frame (seed w) (instant i n k) (offset i)=_
  change Ruler.frame (seed w) (n+lead i) (offset i)=_ at z
  rw [instant,seed,←Ruler.add] at *
  change trace i (age w+(n+lead i+4*unitAt i*k))=_
  rw [←Nat.add_assoc,recurrent (complement i)]
  exact z

end Rule30.TrackChime.Frost.Flight.Stencil
