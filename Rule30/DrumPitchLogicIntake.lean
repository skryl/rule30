import Rule30.DrumPitchLogicOrbit

/-! A new input just beyond the protected register. The first turn
keeps the rear bit and leaves 22 known cells. The following turns
read cell 22 itself, uniformly over every further eastern continuation,
and return both bits to the ordinary 20-cell interface. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake
open DrumMirror.Rail (Held Bounds check)
open Recurrent (frame frame_add)
open Packet Plan.Packed
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 24000000

def first := 226959
def wall (b : Bool) := if b then 362682 else 1018042
def cell (a b : Bool) := join 1 22 (wall b) a.toNat
def port (x : Row) := frame x 1 22

def line : List Nat := [494194,460007,459484,433304,514326,340775,53273,502278,232730,307643,418861,
  192310,424323,83979,344850,91576,392888,116939,153202,153202] ++ codes [11,12,2,13,5]

def hints (a b : Bool) : Bounds := [
  [(25,"33331"),(27,"31333"),(26,"33331"),(26,"13333"),(28,"13333"),(28,"13333"),(27,"31333"),
   (26,"13333"),(28,"13333"),(28,"31333"),(26,"13333"),(28,"33133"),(25,"13333"),(27,"13333"),
   (28,"13333"),(29,"31333"),(28,"13333"),(28,"31333"),(29,"13333"),(30,"13333"),(30,"31333"),
   (31,"13333"),(31,"33331"),(30,"13333"),(32,"13333"),(34,"31333"),(35,"31333"),(38,"31333"),
   (40,"33331"),(42,"31333"),(45,"31333"),(47,"13333"),(48,"13333"),(46,"13333"),(47,"33313")],
  [(23,"13333"),(24,"33331"),(25,"13333"),(28,"31333"),(29,"31333"),(28,"13333"),(31,"31333"),
   (31,"13333"),(31,"33313"),(31,"13333"),(35,"33133"),(36,"13333"),(37,"31333"),(40,"13333"),
   (38,"13333"),(38,"13333"),(40,"31333"),(40,"13333"),(43,"13333"),(42,"13333"),(43,"13333"),
   (43,"13333"),(43,"31333"),(44,"13333"),(42,"13333"),(38,"13333"),(36,"13333"),(36,"33313"),
   (36,"13333"),(36,"33331"),(37,"33133"),(38,"33313"),(40,"13333"),(41,"13333"),(44,"33133")],
  [(25,"33331"),(22,"33331"),(24,"13333"),(27,"33313"),(28,"13333"),(31,"13333"),(26,"13333"),
   (27,"1313131"),(28,"13333"),(30,"13333"),(33,"31333"),(32,"13333"),(33,"31333"),(35,"13333"),
   (36,"31333"),(36,"13333"),(37,"33133"),(40,"33313"),(40,"13333"),(40,"13333"),(42,"13333"),
   (43,"33133"),(43,"31333"),(45,"33133"),(47,"33313"),(47,"33331"),(48,"13333"),(49,"33133"),
   (47,"13333"),(44,"13333"),(44,"13333"),(46,"33133"),(43,"13333"),(42,"33133"),(46,"31333")],
  [(25,"13333"),(27,"13333"),(30,"13333"),(31,"13333"),(31,"33313"),(34,"13333"),(35,"33331"),
   (36,"13333"),(34,"33313"),(31,"33133"),(34,"33133"),(34,"31333"),(34,"33313"),(34,"13333"),
   (35,"13333"),(37,"13333"),(37,"33133"),(35,"13333"),(34,"13333"),(37,"13333"),(36,"13333"),
   (36,"13333"),(38,"13333"),(40,"13333"),(40,"13333"),(40,"33331"),(39,"13333"),(41,"31333"),
   (40,"13333"),(41,"33331"),(41,"33133"),(42,"13333"),(43,"33133"),(40,"33313"),(42,"13333")]][(mk a b).val]!

def script := first::line
def watch (i : Nat) := decide (i%6=2 ∨ i%6=3)
def width (i : Nat) := if watch i then 25 else 17

def follow : List Nat → Nat → Nat
  | [],z => z
  | q::qs,z => follow qs (evolve (join 1 19 q z) 13)

def window (a b : Bool) (i : Nat) := follow (line.take (3*i)) (cell a b)

theorem duration : line.length=35 ∧ script.length=36 := by decide +kernel

theorem safeScript : safe first=true ∧ line.all safe=true := by decide +kernel

theorem lead : ∀b, check 22 (wall b) [first] [(22,if b then "31333" else "33313")]
    20 (entry (mk false b))=true := by decide +kernel

theorem pass : ∀a b, check 20 (entry (mk a b)) line (hints a b) 23 (cell a b)=true :=
  by decide +kernel

theorem windows : ∀a b, ∀i : Fin 12,
    check (width i.val) (window a b i.val) (line.take (3*i.val)) ((hints a b).take (3*i.val))
      23 (cell a b)=true ∧
    (evolve (window a b i.val) 4).testBit 8=false ∧
    (watch i.val=true → (evolve (window a b i.val) 12).testBit 0=false) := by
  decide +kernel

variable {x y : Row} {ys : List Nat} {a b : Bool}

theorem approach (h : Held x (script++ys) 20 (entry (mk false b))) :
    Held (frame x 1) (line++ys) 22 (wall b) :=
  Held.pass (qs:=[first]) (ys:=line++ys) h (by rw [List.all_cons,safeScript.1];rfl) (lead b)

theorem capture (h : Held y (line++ys) 22 (wall b)) :
    Held y (line++ys) 23 (cell (y 22) b) := by
  have u : Has y (0+22) 1 (y 22).toNat := by
    intro i hi
    rw [show i=0 by omega,show (0:Int)+22+↑(0:Nat)=22 by decide]
    cases y 22 <;> rfl
  exact ⟨h.tape,h.data.append u⟩

theorem restore (h : Held y (line++ys) 22 (wall b)) :
    Held (frame y 35) ys 20 (entry (mk (y 22) b)) := by
  have z := (capture h).pass safeScript.2 (pass (y 22) b)
  rw [duration.1] at z
  exact z

/-- Any new value at the eastern port leaves the rear and the western
program intact. This diagnostic does not require changing a pin. -/
theorem replace (h : Held x (script++ys) 20 (entry (mk false b))) (v : Bool) :
    Held (frame (EdgeTrain.put (frame x 1) 22 v) 35) ys 20 (entry (mk v b)) := by
  have t := approach h
  have z : Held (EdgeTrain.put (frame x 1) 22 v) (line++ys) 22 (wall b) := by
    constructor
    · intro i lo hi
      rw [EdgeTrain.put,if_neg (by omega)]
      exact t.tape i lo hi
    intro i hi
    rw [EdgeTrain.put,if_neg (by omega)]
    exact t.data i hi
  have r := restore z
  rw [show EdgeTrain.put (frame x 1) 22 v 22=v by rfl] at r
  exact r

theorem slice (h : Held y (line++ys) 23 (cell a b)) (i : Nat) (l : i<12) :
    Has (frame y (3*i)) 0 (width i) (window a b i) := by
  have p := safeScript.2
  rw [←List.take_append_drop (3*i) line,List.all_append,Bool.and_eq_true] at p
  rw [←List.take_append_drop (3*i) line,List.append_assoc] at h
  have v := (h.pass p.1 (windows a b ⟨i,l⟩).1).data
  rw [List.length_take,duration.1,show min (3*i) 35=3*i by omega] at v
  exact v

def Dark (x : Row) := ∀i,i<12 → Penta.Tern.pin x i=false ∧ (watch i=true → Penta.Tern.lamp x i=false)

theorem quiet (h : Held x (script++ys) 20 (entry (mk false b))) : Dark (film x) := by
  intro i l
  have p := slice (capture (approach h)) i l
  obtain ⟨u,v⟩ := (windows (port x) b ⟨i,l⟩).2
  have eq : frame (stepBy x i) 1=frame (frame x 1) (3*i) := by
    rw [stepBy,←frame_add,←frame_add,Nat.add_comm]
  constructor
  · have t := p.after (m:=9) 4 (by unfold width;split <;> omega)
    rw [Penta.Tern.pin,←place,atStart,DrumMirror.Rail.shift,eq]
    exact (t 8 (by decide)).symm.trans u
  intro w
  have t := p.after (m:=1) 12 (by rw [width,if_pos w];decide)
  rw [←atLamp,←place,atStart,Socket.read,DrumMirror.Rail.shifted,←run_add,eq]
  exact (t 0 (by decide)).symm.trans (v w)

theorem pickup (h : Held x (script++ys) 20 (entry (mk false b))) :
    Held (stepBy x 12) ys 20 (entry (mk (port x) b)) ∧ Dark (film x) := by
  have t := restore (approach h)
  rw [←frame_add] at t
  exact ⟨t,quiet h⟩

/-- A six-cell example to the east of the standard input. The only
variable site among those six is +22 at tick zero. -/
def packet (a b : Bool) := join 1 20 (entry (mk false b)) (8+4*a.toNat)
def launchHint : Bounds := [(23,"13333")]

theorem fresh : ∀a b, agree 20 (packet a b) (entry (mk false b))=true ∧
    check 23 (cell a b) [first] launchHint 26 (packet a b)=true ∧
    (cell a b).testBit 22=a ∧ (packet a b).testBit 22=a ∧
    (∀i : Fin 26,i.val≠22 → (packet a b).testBit i.val=(packet false b).testBit i.val) := by
  decide +kernel

theorem selected (h : Held x (script++ys) 26 (packet a b)) :
    port x=a ∧ Held (stepBy x 12) ys 20 (entry (mk a b)) ∧ Dark (film x) := by
  obtain ⟨w,e,v,_⟩ := fresh a b
  have z := Held.pass (qs:=[first]) (ys:=line++ys) h (by rw [List.all_cons,safeScript.1];rfl) e
  have d : port x=a := (z.data 22 (by decide)).symm.trans v
  have t := pickup (ys:=ys) (b:=b) (x:=x) ⟨h.tape,h.data.replace (by decide) w⟩
  rw [d] at t
  exact ⟨d,t⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake
