import Rule30.HiddenTileHollyNineBeat
import Rule30.HiddenTileHollyNineExample

/-! Launches with five preliminary commands can reach the sensor once.
Every shorter prelude keeps the same site west of all defects. Each
return also contains a common, short interval of zeros. -/
namespace Rule30.HiddenTile.Holly.Home.Nine
open Recurrent (frame)
open Fir (view)
open Rotor.Front.Pair.Compass (stock bit)

def sensor : Int := -869
def anchor (k : Nat) := period*k+952
def active (o : Op) (i : Phase) := cost o.pre=5 ∧ apply o.pre i=0
instance (o : Op) (i : Phase) : Decidable (active o i) := by unfold active;infer_instance
def rhythm (p t : Nat) := bit (548+10*↑t-124*↑p)
def heard (o : Op) (i : Phase) (t : Nat) :=
  if active o i ∧ t=486 then false else rhythm (cost o.pre) t

variable {x y : Row} {f : Feed} {i : Phase} {o : Op} {n : Nat}

theorem Op.bound (o : Op) : cost o.pre≤5 := by
  have a := o.fits
  have b : 5≤(landing o.alt).length := (show ∀q,5≤(landing q).length by decide) _
  omega

theorem mark (i : Phase) : active (opcode 5) i ↔ i=4 := by decide +revert +kernel

theorem resumed (x : Row) (j : Int) (n t : Nat) :
    run x (13*n+t) j=run (frame x n) t (j+6*↑n) := by
  have e : frame x n=view (run x (13*n)) (-6*↑n) := by
    funext k
    rw [frame,view]
    congr 1;omega
  rw [e,Fir.view_run,run_add,view]
  congr 1;omega

theorem flying (g : Held x (turn o y) i) :
    Flight o.alt (frame x (cost o.pre)) 1031 (apply o.pre i) (load o.post y) :=
  ⟨by decide,Held.step (a:=o.pre) g⟩

theorem blank (g : Held x (turn o y) i) (t : Nat) (l : 700≤t) (u : t<710) :
    run x t sensor=false := by
  have q := o.bound
  have a := (sent (y:=cold (arm 1031 (batch (landing o.alt) (load o.post y))))
    (flying g).2).base
  let r := t-13*(cost o.pre+19)
  let j := sensor+6*↑(cost o.pre+19:Nat)
  have e : run (frame (frame x (cost o.pre)) 19) r j=run (fun _ => false) r j := by
    apply light_cone
    intro k b c
    unfold j sensor r at b c
    rw [a _ (by omega),cold,if_neg (by omega)]
  have b (n : Nat) (j : Int) : run (fun _ => false) n j=false := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih => rw [run,Rule30.step,ih,ih,ih];rfl
  rw [b,←Recurrent.frame_add] at e
  rw [show t=13*(cost o.pre+19)+r by unfold r;omega,resumed]
  exact e

theorem listen (g : Held x (turn o y) i) (t : Nat) (l : t≤9500) :
    run x (952+t) sensor=heard o i t := by
  have q := o.bound
  let r := 65-13*cost o.pre+t
  let j := (-115:Int)+6*↑(cost o.pre)
  have a := (flying g).launching.free.hears (j:=j) (t:=r)
    (by unfold rail r j;omega) (by unfold j;omega)
  rw [start,Fir.view_run,view,←run_add] at a
  rw [show 952+t=13*cost o.pre+(887+r) by unfold r;omega,resumed,
    show sensor+6*↑(cost o.pre)= -754+j by unfold sensor j;omega,a,heard]
  have d : (j= -85 ∧ apply o.pre i=0 ∧ r=486) ↔ (active o i ∧ t=486) := by
    unfold active j r
    constructor
    · rintro ⟨b,c,e⟩; exact ⟨⟨by omega,c⟩,by omega⟩
    rintro ⟨⟨b,c⟩,e⟩; exact ⟨by omega,c,by omega⟩
  simp only [d]
  split
  · rfl
  rw [stock,rhythm]
  apply bit.same
  unfold j r
  omega

theorem Aligned.blank (g : Aligned x f 0 i) (k : Nat) (v : Fin 10) :
    run x (period*k+(700+v.val)) sensor=false := by
  rw [run_add]
  exact Nine.blank (g.after k).ready _ (by omega) (by omega)

theorem Aligned.hears (g : Aligned x f 0 i) (k t : Nat) (l : t≤9500) :
    run x (anchor k+t) sensor=heard (f k) (state f 0 i k) t := by
  rw [anchor,Nat.add_assoc,run_add]
  have a := listen (g.after k).ready t l
  rwa [Nat.zero_add] at a

end Rule30.HiddenTile.Holly.Home.Nine
