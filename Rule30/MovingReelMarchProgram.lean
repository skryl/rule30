import Rule30.MovingReelMarchTape

/-!
Serialize the program once. At each handoff the incoming token
is the outgoing token of the previous command. The complete
western tape then encodes precisely the remaining instructions.
-/
namespace Rule30.MovingReel.March.Logic
open Center.Reverse (word)
open ForwardLoom.Braid (view)

def skip (p : Program) (k : Nat) : Program := fun i=>p (k+i)
def defined (p : Program) (k : Nat) := ∀i<k,p i≠none
def evaluate (p : Program) (b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => ((p k).getD .copy).eval (evaluate p b k)

def form (p : Program) (b : Bool) : Nat → Form
  | 0 => if b then .raised else .low
  | k+1 => Form.normal (evaluate p b (k+1))

def boot (p : Program) (b : Bool) : Row := fun j=>if j<0 then field p j else seed b j

variable {p : Program} {z y : Row} {r s : Form} {b : Bool} {k t : Nat}

theorem form_bit (p : Program) (b : Bool) (k : Nat) :
    (form p b k).bit=evaluate p b k := by
  cases k with
  | zero => cases b <;> rfl
  | succ k => exact (Form.canonical _).1

theorem loaded (p : Program) (b : Bool) : Ready (boot p b) p (form p b 0) := by
  refine ⟨fun j l=>by rw [boot,if_pos l],?_⟩
  rw [Center.words_equal (y:=seed b) (b:=0) (fun _ _=>by rw [boot,if_neg (by omega)])]
  rw [form]
  cases b <;> decide +kernel

theorem independent (p : Program) (b c : Bool) (j : Int) (h : j≠3) :
    boot p b j=boot p c j := by rw [boot,boot,common b c j h]

theorem Ready.pin (a : Ready z p r) : z 3=r.bit := by
  have h := Center.word_bit z 0 (by decide : 3<7)
  rw [show (0:Int)+↑(3:Nat)=3 by decide,a.token] at h
  rw [←h];cases r <;> rfl

theorem Ready.uniform (a : Ready z p r) (d : Ready y p s) (h : Active p)
    (l : t≤26) (j : Int) (f : j< -13) : run z t j=run y t j := by
  rw [←show site (-14-j).toNat=j by unfold site;omega,(a.along h l).left,(d.along h l).left]

theorem Ready.next (a : Ready z p r) (h : Active p) :
    Ready (view (run z 26) (-13)) (rest p) (Form.normal ((ctrl p).eval r.bit)) := by
  refine ⟨?_,?_⟩
  · intro j l
    rw [view,(a.returned h).1 _ (by omega),show (-13:Int)+j+13=j by omega]
  rw [Center.words_equal (y:=run z 26) (b:= -13) (fun i _=>by simp [view]),
    (a.returned h).2,(Form.canonical _).2]

theorem Ready.command (a : Ready z p r) (h : Active p) (l : t<26) :
    run z t (-14)=(ctrl p).left.testBit t := by
  rw [←show site 0= -14 by decide,(a.along h (Nat.le_of_lt l)).left,cell,if_pos l,pair]

theorem chain (p : Program) (k : Nat) : rest (skip p k)=skip p (k+1) := by
  funext j
  rw [rest,skip,skip,show k+(j+1)=k+1+j by omega]

theorem execute (h : defined p k) (b : Bool) :
    Ready (station (boot p b) k) (skip p k) (form p b k) := by
  induction k with
  | zero =>
    rw [station,Nat.mul_zero,run,show position 0=0 by decide,
      show view (boot p b) 0=boot p b by funext j;simp [view],
      show skip p 0=p by funext j;simp [skip]]
    exact loaded _ _
  | succ k ih =>
    have f : Active (skip p k) := h k (by omega)
    have g := (ih (fun i l=>h i (by omega))).next f
    rw [chain,form_bit] at g
    rw [nextStation,form,evaluate]
    exact g

theorem read (h : defined p k) (b : Bool) :
    run (boot p b) (26*k) (position k+3)=evaluate p b k :=
  (execute h b).pin.trans (form_bit ..)

theorem feedback (h : defined p (k+1)) (b : Bool) :
    let x := boot p b
    run x (26*(k+1)) (position (k+1)+3)=
      ((p k).getD .copy).eval (run x (26*k) (position k+3)) := by
  dsimp only
  rw [read h,read (k:=k) (fun i l=>h i (by omega)),evaluate]

theorem xorGate {u : Bool} (e : p k=some (if u then .invert else .copy))
    (h : defined p (k+1)) (b : Bool) :
    let x := boot p b
    let v := run x (26*k+16) (position k-14)
    v=u ∧ run x (26*(k+1)) (position (k+1)+3)=(run x (26*k) (position k+3) ^^ v) := by
  have d := execute (p:=p) (k:=k) (fun i l=>h i (by omega)) b
  have f : Active (skip p k) := h k (by omega)
  have g := d.command f (t:=16) (by decide)
  rw [station,ForwardLoom.Braid.view_run,view,←run_add,ctrl,skip,Nat.add_zero k,e] at g
  dsimp only
  rw [feedback h b,show position k-14=position k+(-14) by omega,g,e]
  generalize run (boot p b) (26*k) (position k+3)=v
  cases u <;> cases v <;> decide +kernel

end Rule30.MovingReel.March.Logic
