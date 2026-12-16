import Rule30.DrumPitchLogicIntakeALU

/-! Three programmable deliveries suffice for every map on two bits.
Each 12-bit certificate contains three four-bit truth tables, in
execution order from the low end. Two deliveries cannot realize
the map with front AND and constant zero rear. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.ALU
open DrumMirror.Rail (Held)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def packed :=
0x20930821820830b30a31a75328b38a29a28a20b7ac21a20a30d30c31c75530f30e31e557514baa51555532d32c33c57528d38c29c28c512bac51355328f38e29e28e2ad3ac2bc2ac20d7aa21c20c32b32a33a5732ab3aa2ba2aa20f32821e20e301300587341303302b5a3433833825853c37a55a45a55e5305304b5c345307106107147ba31041051453251241251653853845833c5ba51021031433871001011413a51a41a51e57a35a25a35e33231221231633a31a21a31e332112012116121158e210251313b5331235329358c2922d32135ac212253315b5531435531710e10f15751c10c10d15533512c12d17529558a2942d551a10a10b1532971080090082b51ac00b00a2155aa21425533312a12b1732b31aa00d00c21712800f00e20134825820075a34a35a34b2833ca2da2822035ec25a20275c34c35c34d55e14e15e14f55c14c15c14d57c16c17c16d2853cc2dc28455a14a15a14b2871480010002a51ec0030022055ea25c20457a16a17a16b2a31ea005004207168007006

def decode (a b c d : Data) (i : Nat) : Gate :=
  let n := a.val+4*b.val+16*c.val+64*d.val
  ⟨(packed >>> (12*n+4*i))%16,by omega⟩

def part (f : Update) := decode (f 0) (f 1) (f 2) (f 3)

theorem verifiedTriples : ∀a b c d u,
    move (decode a b c d 2) (move (decode a b c d 1) (move (decode a b c d 0) u))=
      Logic.image a b c d u := by decide +kernel

theorem compiled (f : Update) (u : Data) :
    move (part f 2) (move (part f 1) (move (part f 0) u))=f u := by
  unfold part
  rw [verifiedTriples]
  rcases (by decide : ∀i : Data,i=0 ∨ i=1 ∨ i=2 ∨ i=3) u with h|h|h|h <;> rw [h] <;> rfl

/-- The lower bound is for the delivery instruction above. -/
theorem twoInsufficient : ∀g h,¬∀u,move h (move g u)=Logic.image 0 0 0 2 u := by
  decide +kernel

def block (f : Update) := (gate (part f 0)).append
  ((gate (part f 1)).append (gate (part f 2)))

theorem length (f : Update) : (block f).blocks=324 := rfl

theorem result (f : Update) (x : Row) (u : Data) : (block f).result x u=f u := compiled f u

theorem layout (f : Update) : (block f).commands=
    line (part f 0)++(line (part f 1)++line (part f 2)) := rfl

/-- The original program suffix is preserved. Changing the first
data lamp changes the argument to the full update. -/
theorem writeBlock {x : Row} {u : Data} {ys : List Nat} {f : Update}
    (h : Held x ((block f).commands++ys) 20 (entry u)) (v : Bool) :
    Penta.Tern.lamp (film x) 50=front u ∧
      Held (stepBy (Delay.revised x v) 273) ys 20 (entry (f (Delay.patch u v))) := by
  rw [layout,List.append_assoc,List.append_assoc] at h
  have z := writeGate (g:=part f 0) h v
  have y := (issue (g:=part f 1) z.2).1
  have t := (issue (g:=part f 2) y).1
  rw [←stepBy_add,←stepBy_add,compiled] at t
  exact ⟨z.1,t⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.ALU
