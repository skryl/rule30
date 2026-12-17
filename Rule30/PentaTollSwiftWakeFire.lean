import Rule30.PentaTollSwiftWakeStation

/-!
Fire the reflected NAND table once, then complement the resulting
phase forever. This is one western installation for all four inputs.
No flip, restart or overwrite occurs during the run. The actual
NAND output loads the stationary register and the seventh digit of
the moving register. Both registers keep operating indefinitely.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Fire
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.HiddenTile
open Transit.Front (Rays)
open Rotor.Front.Pair.Compass.Pulse (dark)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines Determined)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2300000

def west := Bounce.Pulse.p.join flipStation.tape

def row (q b : Bool) : Row := fun i =>
  if i<0 then west i else seed q b i

def input (w : List Bool) := row (w[0]?.getD false) (w[1]?.getD false)
def machine := Diagonal.Packets.Spatial.encode (row false false) 139074 278148 17 input

theorem loaded (q b : Bool) : Loaded (row q b) q b := by
  intro j
  rw [row,if_neg (by omega)]
  exact layout _ _ _

theorem held (q b : Bool) : Five.Held (row q b) west (Key.burst.addr (q,b)) := by
  constructor
  · intro i l
    rw [row,if_pos l]
  intro i l
  rw [row,if_neg (by omega),seed,install,if_neg (by omega),if_pos (by omega),
    show ((0:Int)+↑i).toNat=i by omega]

theorem fly (q b : Bool) :
    Eye.Boarding (drift (row q b) 10270 (-4740)) flipStation.tape (Bounce.Pulse.p.update q b) := by
  have a := Key.burst.carries Bounce.Pulse.p.destination (q,b)
    (y:=Rule30.Penta.Toll.gate (Eye.flight flipStation.tape)) (held q b)
  have g := egress (y:=Eye.flight flipStation.tape) a
  rw [Rule30.Penta.Toll.more] at g
  exact g

theorem first (q b : Bool) :
    Ready (run (row q b) 69537) ∧ run (row q b) 69537 5=(!(q && b)) := by
  have g := Attach.landed (fly q b)
  have w := warm flipStation.tape (Bounce.Pulse.p.update q b) (Attach.east (run (row q b) 69193))
  rw [←g,←run_add,show 69193+344=69537 by decide] at w
  have m (z : Row) (q r : Bool) (e : Five.Held z flipStation.tape (Eye.state q r)) :
      Ready z ∧ z 5=q :=
    ⟨⟨q,r,e⟩,(EyeLatch.read (q:=q) (b:=r) e).2.1⟩
  have e : Bounce.Pulse.p.update q b=(!(q && b)) := by cases q <;> cases b <;> rfl
  rw [←e]
  exact m _ _ _ w

theorem feedback (q b : Bool) :
    run (row q b) 69537 5=run (row q b) 1 5 ∧
      run (row q b) 69537 5=run (row q b) 69537 69542 :=
  ⟨(first q b).2.trans (loaded q b).physical.1.symm,
    (first q b).2.trans ((loaded q b).parallel 0).2.1.symm⟩

theorem installed (w : List Bool) : machine.row w=input w := by
  have d : Determined (row false false) (-1-↑(139074:Nat)) 278148 := by
    apply determines (t:=139074) (s:=69537) (d:=69537) (by decide) (by decide)
    intro j l
    have a := (first false false).1.west 0 (j+139074) (by omega)
    have id0 (z : Row) : run z (69537*0)=z := rfl
    rw [id0] at a
    rw [←run_add] at a
    rw [right,right,show j+↑(69537:Nat)+↑(69537:Nat)=j+↑(139074:Nat) by omega]
    exact a
  apply d.encoded (n:=139074) (m:=17) (f:=input) w
  · intro i l
    rw [input,row,if_pos l,row,if_pos l]
  intro i l
  exact (loaded _ _).empty _ (by omega)

theorem literal (q b : Bool) : machine.row [q,b]=row q b := installed [q,b]

theorem size (w : List Bool) :
    (machine.data w).length+machine.left.bits.length≤139074+17+2^278148 := by
  unfold machine
  exact Diagonal.Packets.Spatial.budget (row false false) 139074 278148 17 input w

private theorem backward {x : Row} {b j : Int} {p t : Nat} (e : Clear x b)
    (g : Rightmost (Ruler.frame (run x p) t) (run x p) j) :
    Rightmost (Ruler.frame x t) x (j-p) := by
  have a : Ruler.frame (run x p) t=run (Ruler.frame x t) p := by
    funext k
    have c := congrFun (Ruler.add x t p) (k-p)
    rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,
      show k-↑p+↑(t+p:Nat)=k+↑t by omega] at c
    rw [Ruler.frame,←run_add,Nat.add_comm p t]
    exact c
  rw [a] at g
  have ne : Ruler.frame x t≠x := by
    intro v
    rw [v] at g
    exact g.1 rfl
  have eq (k : Int) (l : k>b) : Ruler.frame x t k=x k :=
    ((dark e _).2 _ l).trans (e _ l).symm
  obtain ⟨k,m⟩ := exists_rightmost ne eq
  have v := g.unique (m.after p)
  rw [v,Int.add_sub_cancel]
  exact m

theorem register (q b : Bool) :
    ∃ r, Rays (row q b) 1 r ∧ Rays (row q b) 69537 r ∧
      (∀ i, (5:Int)-↑(69537*2^i:Nat)-139074≤r i ∧ r i<16) ∧
      ∀ i : Fin 8, r i.val=address i.val := by
  have e := loaded q b
  have z : Clear (run (row q b) 69537) (16+69537) := by
    intro j l
    have u := (dark e.empty 69537).2 (j-69537) (by omega)
    rw [Ruler.frame,show j-69537+↑(69537:Nat)=j by omega] at u
    exact u
  obtain ⟨a,h,f⟩ := (first q b).1.rays z
  let r (i : Nat) := a i-69537
  have u : Rays (row q b) 69537 r := fun i => backward e.empty (h i)
  have v := unit u e.empty
  refine ⟨r,v,u,?_,e.addresses v⟩
  intro i
  have g := f i
  unfold r
  omega

theorem next (q b : Bool) (k : Nat) :
    run (row q b) (69537*(k+2)) 5=(!run (row q b) (69537*(k+1)) 5) := by
  have h := (first q b).1.returned k
  dsimp only at h
  rw [←run_add,←run_add,←run_add,←run_add] at h
  rw [show 69537*(k+2)=69537+(69537*k+69537) by omega,
    show 69537*(k+1)=69537+69537*k by omega]
  exact h.1.trans h.2.1

theorem phase (q b : Bool) (k : Nat) :
    run (row q b) (69537*(k+1)) 5=(run (row q b) 1 5 ^^ decide (k%2=1)) := by
  induction k with
  | zero => exact (feedback q b).1.trans (Bool.xor_false _).symm
  | succ k ih =>
    rw [next,ih]
    by_cases l : k%2=1
    · simp [l,show (k+1)%2≠1 by omega]
    simp [l,show (k+1)%2=1 by omega]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Fire
