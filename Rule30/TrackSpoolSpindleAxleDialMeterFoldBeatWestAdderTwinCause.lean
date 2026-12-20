import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderTwin

/-!
An update to a real sum bit in the first register can control
a complete addition to the second. The trial touches one physical
site. Both later operands come from the same untouched program.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder
namespace Twin
set_option maxRecDepth 5100
set_option maxHeartbeats 1800000

def chain (n : Nat) := List.replicate n (true,false)
def test (n : Nat) (v : Register) := (true,false)::(chain n ++ load v false)
def trial (x : Row) (t : Nat) (d : Bool) := alter x (t+4) 4 d

variable {n m t : Nat} {c : Bool} {x : Row} {v u : Register}

theorem pass (n : Nat) : Passes (chain n) := by
  intro p h
  have z : p=(true,false) := (List.mem_replicate.mp h).2
  subst p
  decide

theorem launched (h : Machine x t c (test n v)) :
    let s := t+6+6*n
    result x (t+4)=(!c) ∧ result x s=c ∧ read x s v.length=bits v+c.toNat := by
  have a := h.next.after (load v false)
  rw [passthrough (pass n),chain,List.length_replicate,
    show carry (true,false) c=c by cases c<;>decide] at a
  have g := a.add
  rw [length,(payload _ _).1,(payload _ _).2] at g
  refine ⟨h.sum.trans ?_,a.here,by simpa using g⟩
  cases c <;> decide

theorem edited (h : Machine x t c (test n v)) (d : Bool) :
    let a := t+4
    let i : Int := 4-↑a
    let y := Guard.trial x a i d
    let s := 2+6*n
    y i=d ∧ (∀j,j≠i → y j=Rule30.run x a j) ∧
    Rule30.run y s (i-↑s)=(!d) ∧
    copy (trial x t d) s v.length=load v false ∧
    read (trial x t d) s v.length=bits v+(!d).toNat := by
  have a := (h.edit d).after (load v false)
  rw [passthrough (pass n),chain,List.length_replicate,
    show update (true,false) d=(!d) by rfl] at a
  have z := a.here
  rw [result,location,show (4:Int)-↑(t+4+(2+6*n):Nat)=4-↑(t+4:Nat)-↑(2+6*n:Nat) by omega] at z
  have g := a.add
  rw [length,(payload _ _).1,(payload _ _).2] at g
  have p := a.inspect
  rw [length] at p
  exact ⟨if_pos rfl,fun _ r=>if_neg r,z,p,by simpa [trial] using g⟩

theorem changes (h : Machine x t c (test n v)) :
    read (trial x t (!(result x (t+4)))) (2+6*n) v.length≠read x (t+6+6*n) v.length := by
  obtain ⟨z,_,g⟩ := launched h
  rw [z,Bool.not_not,g,(edited h c).2.2.2.2]
  cases c <;> simp

theorem always (u v : Register) :
    let w := program u v true
    let x := compact w
    let s := 6*u.length
    result x s=decide (0<bits u) ∧
    low x 0 u.length=(if bits u=0 then 2^u.length-1 else bits u-1) ∧
    read x s v.length=bits v+(decide (0<bits u)).toNat := by
  simpa only [Nat.zero_add] using transfer (u:=u) (v:=v) (on _)

theorem issued {p : Int} {b : Bool}
    (h : Live x n t p b (program u v false)) :
    let s := n+6*u.length
    let flag := (!b && decide (bits u+1=2^u.length))
    result x s=flag ∧
    low x n u.length=(bits u+(!b).toNat)%2^u.length ∧
    read x s v.length=bits v+flag.toNat :=
  increment h.original

end Twin
end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder
