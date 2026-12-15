import Rule30.WatchHeadCanalChimeLeadStage

/-! Two raw clocks on a single unedited orbit. The slow clock
retains its original Binary rank across the entire computation.
The fast clock supplies a finite six-bit display in each frame. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
open Fast (Clock)
open Ruler (frame)

def completed (xs : List Letter) := rank xs+85*2^count xs
def stage (xs : List Letter) := 2048*completed xs+896
def physical (xs : List Letter) (a : Bool) := assembled (stage xs) a

theorem translated (x : Row) (t u : Nat) (i : Int) :
    frame x (t+u) i=frame (run x t) u (i+↑t) := by
  rw [frame,run_add,frame,Int.natCast_add,Int.add_assoc]

private theorem earlier {x y : Row} {t : Nat} {b d : Int}
    (h : ∀i≥b,frame x t i=frame y t i) (p : ∀i>d,x i=y i) : ∀i≥b,x i=y i := by
  suffices g : ∀n : Nat,∀i≥b,d-↑n<i → x i=y i from
    fun i l => g (d-i+1).toNat i l (by omega)
  intro n
  induction n with
  | zero => intro i _ e;exact p i (by omega)
  | succ n ih =>
    intro i l v
    by_cases e : x i=y i
    · exact e
    have u : Rightmost x y i := ⟨e,fun j w => ih _ (by omega) (by omega)⟩
    exact False.elim ((Ruler.front u t).1 (h i l))

theorem fixed (t : Nat) (a : Bool) :
    ∀i≥wire t,frame (assembled t a) 2 i=assembled t a i := by
  apply earlier (t:=t) (d:=wire t+2)
  · intro i l
    rw [←Ruler.add,Nat.add_comm,translated,frame,arrival,frame,arrival]
    exact (sender (depth t) a).H _ (by change edge t+39≤i+↑t;unfold wire at l;omega)
  intro i l
  have z : ∀j≥i,assembled t a j=(fun _ : Int => false) j := by
    intro j u
    exact right t a 0 (by omega) j (by omega)
  rw [Ruler.same z 2 i (by omega),z i (by omega)]
  rfl

variable (xs : List Letter) (a : Bool)

def fast : Clock where
  x := physical xs a
  d := wire (stage xs)
  P := 2
  E := Binary.age 0 (input xs a)
  B := fun j => witness 0 (wire (stage xs)) (2^(1+j))
  H := fixed _ _
  L := by
    intro j
    have h := (west (stage xs) a).changed (wire (stage xs)) (1+j)
    rw [Nat.pow_add] at h ⊢
    exact h

theorem fastFixed (u : Nat) : ∀i≥wire (stage xs),
    frame (physical xs a) (2*u) i=physical xs a i := by
  have h := (fast xs a).fixed u
  unfold Clock.row at h
  simp only [fast] at h
  exact h

def slow : Clock where
  x := physical xs a
  d := wire (stage xs)
  P := 2048
  E := Binary.age 0 (input xs a)
  B := fun j => witness 0 (wire (stage xs)) (2^(11+j))
  H := by
    rw [show 2048=2*1024 by decide]
    exact fastFixed xs a 1024
  L := by
    intro j
    have h := (west (stage xs) a).changed (wire (stage xs)) (11+j)
    rw [Nat.pow_add] at h ⊢
    exact h

theorem arrived : run (physical xs a) (stage xs)=board (depth (stage xs)) a :=
  arrival _ _

theorem loaded : Binary.Loaded (slow xs a) program := by
  apply Eq.trans _ (Chime.loaded (depth (stage xs)) a)
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  have e := fastFixed xs a (1024*completed xs+448) (wire (stage xs)+↑i.val) (by omega)
  rw [show 2*(1024*completed xs+448)=stage xs by unfold stage;omega,frame,arrived] at e
  simp only [slow,sender]
  apply e.symm.trans
  change _=board (depth (stage xs)) a (edge (stage xs)+39+↑i.val)
  rw [show wire (stage xs)+↑i.val+↑(stage xs)=edge (stage xs)+39+↑i.val by unfold wire;omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
