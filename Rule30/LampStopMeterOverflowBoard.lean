import Rule30.LampStopMeterOverflowDrive

/-!
Installation at any chosen physical port j, with any requested
continuation strictly west of j. All three input bits are literal.
Every other cell of the row is independent of k.
-/
namespace Rule30.Grid.Revisit.Visit.Three.Overflow
open Ruler (frame)
open HiddenTile (Strip)
open HiddenTile.Fir (view_run)
open HiddenTile.Restart (under)
set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option Elab.async false

def mount (c : Choice) (j : Int) (y : Row) (k : Nat) : Row := fun i =>
  if i<j-↑c.ticks then under c.pilot j c.ticks y i
  else if j+38<i then wind 0 (i-(j+38)) else (c.startWord k).testBit (j+38-i).toNat

def axis (x : Row) (j : Int) := HiddenTile.Fir.view x (j+38)
def edited (x : Row) (j : Int) (e : Bool) : Row := fun i =>
  if i=j+6 then run x 5 i ^^ e else run x 5 i

variable {c : Choice} {j : Int} {y x : Row} {k : Nat}

theorem duration (c : Choice) : 29≤c.ticks ∧ c.ticks≤30 ∧ c.ticks+38=c.ray := by
  have s := c.size
  unfold Choice.ticks;omega

theorem installed (c : Choice) (j : Int) (y : Row) (k : Nat) :
    Controlled c (axis (mount c j y k) j) k := by
  have a := duration c
  constructor
  · intro z l
    rw [axis,HiddenTile.Fir.view,mount,if_neg (by omega),if_pos (by omega),
      show j+38+z-(j+38)=z by omega]
  intro r l
  rw [western,axis,HiddenTile.Fir.view,mount,if_neg (by omega),if_neg (by omega),
    show (j+38-(j+38+ -↑r):Int).toNat=r by omega]

theorem independent (c : Choice) (j : Int) (y : Row) (k v : Nat)
    (i : Int) (a : i≠j+1) (b : i≠j+3) (d : i≠j+5) :
    mount c j y k i=mount c j y v i := by
  unfold mount Choice.startWord
  split
  · rfl
  split
  · rfl
  rename_i l
  let r := (j+38-i).toNat
  have h : r≠33 ∧ r≠35 ∧ r≠37 ∧ r<69 := by
    have e := duration c
    unfold r;omega
  have t : ∀k : Fin 8,∀u : Fin 69,u.val≠33 → u.val≠35 → u.val≠37 →
      (word k).testBit u=(word 0).testBit u := by decide +kernel
  have u (k : Nat) : (word k).testBit r=(word 0).testBit r := by
    rw [←modWord k]
    exact t ⟨k%8,by omega⟩ ⟨r,h.2.2.2⟩ h.1 h.2.1 h.2.2.1
  rw [Nat.testBit_or,Nat.testBit_or,u k,u v]

theorem literals (c : Choice) (j : Int) (y : Row) (k : Nat) :
    let x := mount c j y k
    x (j+1)=k.testBit 2 ∧ x (j+3)=k.testBit 1 ∧ x (j+5)=k.testBit 0 := by
  obtain ⟨a,_,b,_,d⟩ := (installed c j y k).aligned.showing
  rw [axis,HiddenTile.Fir.view,show j+38+ -33=j+5 by omega] at a
  rw [axis,HiddenTile.Fir.view,show j+38+ -35=j+3 by omega] at b
  rw [axis,HiddenTile.Fir.view,show j+38+ -37=j+1 by omega] at d
  exact ⟨d,b,a⟩

theorem unchanged (x : Row) (j : Int) : edited x j false=run x 5 := by
  funext i; simp [edited]

theorem viewEdit (x : Row) (j : Int) (e : Bool) :
    HiddenTile.Fir.view (edited x j e) (j+43)=changed (frame (axis x j) 5) e := by
  funext i
  rw [HiddenTile.Fir.view,edited,changed,frame,axis,view_run,HiddenTile.Fir.view,
    show j+38+(i+↑(5:Nat))=j+43+i by omega]
  simp only [show (j+43+i=j+6) ↔ i= -37 by omega]

theorem original (h : Controlled c (axis x j) k) (i : Nat) (l : i<c.ticks) :
    Strip (frame x i) (j-↑c.ticks) 2 (c.pilot i) := by
  have g : Strip (frame (axis x j) i) (-↑c.ray) 2 (c.pilot i) := by
    by_cases u : i<5
    · exact h.before _ u
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 5≤i)
    rw [Ruler.add]
    have f := h.after false v (by omega)
    have d : changed (frame (axis x j) 5) false=frame (axis x j) 5 := by
      funext r;simp [changed]
    rwa [d] at f
  intro r w
  have d := g r w
  have q := duration c
  rw [frame,axis,view_run,HiddenTile.Fir.view,
    show j+38+(-↑c.ray+↑r+↑i)=j-↑c.ticks+↑r+↑i by omega] at d
  exact d

theorem common (c : Choice) (j : Int) (y : Row) (k : Nat) :
    ∀i : Int,i<j → run (mount c j y k) c.ticks i=y i := by
  have u := installed c j y k
  have v := HiddenTile.Restart.realized (x:=mount c j y k) (y:=y) (t:=0)
    (j:=j) (d:=c.ticks) (c:=c.pilot)
    (fun i l => by rw [run,mount,if_pos l])
    (fun i l => by rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero];exact original u i l)
  simpa only [Nat.zero_add] using v

end Rule30.Grid.Revisit.Visit.Three.Overflow
