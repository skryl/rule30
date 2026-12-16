import Rule30.DrumPitchLogicIntakeRelayAffine

/-! A programmable two-slot instruction. The first slot is the
same writable stop card. The second has no high pin or sampled
lamp and implements an arbitrary Boolean front update. Only the
last six operations of that slot depend on the requested function.
Both slots obey the same visible XOR phase law. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.ALU
open DrumMirror.Rail (Held)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

abbrev Gate := Fin 16
def move (g : Gate) (u : Data) := mk (g.val.testBit u.val) (xor (rear u) (front u))
def parked (u : Data) := mk false (xor (rear u) (front u))

def tails : List Ops :=
[
  [8,2,10,17,2,17],
  [10,10,2,7,7,6],
  [8,2,2,2,10,7],
  [2,3,12,12,17,15],
  [2,3,12,12,10,8],
  [2,10,2,2,13,5],
  [8,2,10,17,2,9],
  [10,10,7,12,9,17],
  [2,13,7,2,4,5],
  [8,2,10,17,6,2],
  [10,2,2,2,13,5],
  [8,2,3,12,8,2],
  [2,3,2,2,10,17],
  [2,3,12,12,10,16],
  [2,13,7,2,3,17],
  [8,3,12,2,8,2]]
def delivery (g : Gate) : Ops := List.replicate 48 2++tails[g.val]!
def line (g : Gate) := codes Delay.launch++codes (delivery g)
def Signals (x : Row) (u : Data) :=
  Delay.Display (film x) u ∧ Delay.Display (film (stepBy x 54)) (parked u)

theorem values : ∀g u,
    front (move g u)=g.val.testBit u.val ∧ rear (move g u)=xor (rear u) (front u) ∧
    front (parked u)=false ∧ rear (parked u)=rear (move g u) := by decide

theorem sizes : ∀g,(delivery g).length=54 := by decide +kernel

theorem cost (g : Gate) : (line g).length=3*108 := by
  have h : Delay.launch.length=54 := Delay.size true false
  rw [line,List.length_append,Logic.length,Logic.length,h,sizes]

private def key (u : Data) : Socket.Idx := [17,2,12,7][(Delay.advance true u).val]!

private theorem header : ∀g u,
    codes (delivery g)=Socket.seq (key u)++codes ((delivery g).drop 1) ∧
    word (fullState (Delay.advance true u))=(Socket.spec (key u)).input ∧
    30<(Socket.spec (key u)).n ∧
    (Socket.early (key u)).testBit 30=rear (parked u) := by decide +kernel

theorem verified : ∀g u,
    Delay.valid (parked u) (entryState (move g u)) 0 (delivery g)
      (fullState (Delay.advance true u))=true := by decide +kernel

variable {x : Row} {ys : List Nat} {u : Data} {g : Gate}

theorem dispatch
    (h : Held x (codes (delivery g)++ys) 20 (word (fullState (Delay.advance true u)))) :
    Held (stepBy x 54) ys 20 (entry (move g u)) ∧ Delay.Display (film x) (parked u) := by
  have z := Delay.runOps h (verified g u)
  rw [sizes,(Logic.packet _).1] at z
  have pin := (z.2 0 (by decide)).1
  rw [Penta.Tern.pin,zero] at pin
  obtain ⟨v,w,t,e⟩ := header g u
  rw [v,List.append_assoc,w] at h
  have back : film x 2=rear (parked u) := ((Socket.short h) 30 t).symm.trans e
  refine ⟨z.1,pin,back,?_,?_⟩
  · intro i hi r
    have f := (z.2 i r).1
    simpa [show (i==0)=false from beq_eq_false_iff_ne.mpr (by omega)] using f
  intro k hk
  have f := Delay.samples (parked u) ⟨k,hk⟩
  have lamp (i : Nat) (small : i<54) (watched : watch i=true) :
      Penta.Tern.lamp (film x) i=Delay.high (parked u) i := by
    simpa only [Nat.zero_add] using (z.2 i small).2 (by rw [Nat.zero_add];exact watched)
  exact ⟨(lamp _ (by omega) (by unfold watch;simp)).trans f.1,
    (lamp _ (by omega) (by unfold watch;simp)).trans f.2⟩

theorem issue (h : Held x (line g++ys) 20 (entry u)) :
    Held (stepBy x 108) ys 20 (entry (move g u)) ∧ Pins (film x) u ∧ Signals x u := by
  rw [line,List.append_assoc] at h
  have z := Delay.runSlot (a:=true) (b:=false) (u:=u) (by decide)
    (x:=x) (ys:=codes (delivery g)++ys)
    (by rw [Delay.label,if_pos rfl,(Logic.packet _).1];exact h)
  have w := dispatch (u:=u) (g:=g) (ys:=ys) z.1
  rw [←stepBy_add] at w
  rw [(by decide : ∀r,Delay.visible true r=r)] at z
  have first : ∀q,codes Delay.launch=Socket.seq (beginAt q)++codes (Delay.launch.drop 1) := by
    decide +kernel
  rw [first u,List.append_assoc] at h
  exact ⟨w.1,⟨z.2.1,z.2.2.1,(openGate (u:=u) h).2⟩,z.2,w.2⟩

def gate (g : Gate) : Stage where
  blocks := 108
  positive := by decide
  commands := line g
  cost := cost g
  result := fun _ => move g
  signals := Signals
  execute := issue

theorem writeGate (h : Held x (line g++ys) 20 (entry u)) (v : Bool) :
    Penta.Tern.lamp (film x) 50=front u ∧
      Held (stepBy (Delay.revised x v) 57) ys 20 (entry (move g (Delay.patch u v))) := by
  rw [line,List.append_assoc,←(Logic.packet _).1] at h
  have z := Delay.insert h v
  have w := (dispatch (u:=Delay.patch u v) (g:=g) (ys:=ys) z.2).1
  rw [←stepBy_add] at w
  exact ⟨z.1,w⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.ALU
