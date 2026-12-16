import Rule30.DrumPitchLogicIntake
import Rule30.DrumPitchLogicNinePanel

/-! Alternate twelve input blocks and a nine-way card indefinitely.
The data source is a literal cell 22 sites east of the current command
boundary. Its value may depend on earlier cards. No external copy or
overwrite occurs in the ordinary recurrence. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Nine
open DrumMirror.Rail (Held shifted)
open Recurrent (frame frame_add)
open Rotor.Front.Pulse (eventuallyRepeats half_period)
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 5000000

def program (p : Radix.Plan) : Supply.Script := fun j => script++Radix.slot (p j)

def base (p : Radix.Plan) (a b : Bool) (tail : Row) : Row := fun i =>
  if i<0 then Supply.west (program p) 0 i else
    if i<26 then (packet a b).testBit i.toNat else tail (i-7)

def row (p : Radix.Plan) (a b : Bool) (tail : Row) := DrumMirror.Rail.shift (base p a b tail) (-7)

def input (x : Row) (j : Nat) := port (stepBy x (66*j))

def phase (p : Radix.Plan) (x : Row) (b : Bool) : Nat → Bool
  | 0 => b
  | j+1 => xor (phase p x b j) (input x j && (p j).toggle)

def Stored (p : Radix.Plan) (j : Nat) (x : Row) (b : Bool) :=
  ∀m,Held x (Supply.tape (program p) j m) 20 (entry (mk false b))

theorem positive (p : Radix.Plan) (j : Nat) : 0<(program p j).length := by
  rw [program,List.length_append,Radix.cost];omega

variable {p : Radix.Plan} {j : Nat} {x : Row} {b : Bool}

theorem Stored.admit (h : Stored p j x b) (m : Nat) :
    Radix.Ready (film (stepBy x 12)) (Supply.tape (program p) (j+1) m) (p j) (mk (port x) b) ∧
    Dark (film x) := by
  have z := h (m+1)
  rw [Supply.tape,program,List.append_assoc] at z
  obtain ⟨r,t⟩ := pickup z
  exact ⟨Radix.enter (c:=p j) r,t⟩

theorem Stored.next (h : Stored p j x b) :
    Stored p (j+1) (stepBy x 66) (xor b (port x && (p j).toggle)) := by
  intro m
  have t := (Radix.runSlot (h.admit m).1).1
  rw [Radix.result,(by decide : ∀a b,rear (mk a b)=b),(by decide : ∀a b,front (mk a b)=a),
    toRelease,←stepBy_add,←stepBy_add] at t
  exact t

/-- A diagnostic at an arbitrary receipt changes only the sampled
site. The next card consumes that value, with the rear bit intact. -/
theorem Stored.write (h : Stored p j x b) (v : Bool) :
    let y := frame (EdgeTrain.put (frame x 1) 22 v) 35
    (∀m,Radix.Ready (film y) (Supply.tape (program p) (j+1) m) (p j) (mk v b)) ∧
      Stored p (j+1) (stepBy y 54) (xor b (v && (p j).toggle)) := by
  have t (m : Nat) : Radix.Ready (film (frame (EdgeTrain.put (frame x 1) 22 v) 35))
      (Supply.tape (program p) (j+1) m) (p j) (mk v b) := by
    have z := h (m+1)
    rw [Supply.tape,program,List.append_assoc] at z
    exact Radix.enter (c:=p j) (replace z v)
  refine ⟨t,fun m => ?_⟩
  have e := (Radix.runSlot (t m)).1
  rw [Radix.result,(by decide : ∀a b,rear (mk a b)=b),(by decide : ∀a b,front (mk a b)=a),
    toRelease,←stepBy_add] at e
  exact e

variable (p : Radix.Plan) (a b : Bool) (tail : Row)

theorem initial (m : Nat) :
    Held (base p a b tail) (Supply.tape (program p) 0 m) 26 (packet a b) := by
  constructor
  · intro i l h
    rw [base,if_pos h]
    exact Supply.supplies _ (positive p) 0 m i l h
  intro i l
  rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem boot : Stored p 0 (base p a b tail) b :=
  fun m => ⟨(initial p a b tail m).tape,(initial p a b tail m).data.replace
    (by decide) (fresh a b).1⟩

theorem source : row p a b tail 15=a ∧ run (row p a b tail) 13 9=a := by
  have z := initial p a b tail 1
  rw [Supply.tape,program,List.append_assoc] at z
  have e := (selected z).1
  rw [row,shifted]
  exact ⟨(fresh a b).2.2.2.1,e⟩

theorem only (i : Int) (l : i≠15) : row p a b tail i=row p false b tail i := by
  simp only [row,DrumMirror.Rail.shift,base]
  split
  · rfl
  split
  · exact (fresh a b).2.2.2.2 ⟨(i- -7).toNat,by omega⟩ (by change (i- -7).toNat≠22;omega)
  rfl

theorem exterior (i : Int) (h : 19≤i) : row p a b tail i=tail i := by
  rw [row,DrumMirror.Rail.shift,base,if_neg (by omega),if_neg (by omega),show i- -7-7=i by omega]

theorem epoch (j : Nat) :
    Stored p j (stepBy (base p a b tail) (66*j)) (phase p (base p a b tail) b j) := by
  induction j with
  | zero => rw [Nat.mul_zero,stepBy_zero];exact boot p a b tail
  | succ j ih => rw [Nat.mul_succ,stepBy_add,phase];exact ih.next

theorem site (j : Nat) : input (base p a b tail) j=
    run (row p a b tail) (2574*j+13) (9-1188*(j:Int)) := by
  rw [input,port,stepBy,←frame_add,frame,row,shifted]
  rw [show 13*(3*(66*j)+1)=2574*j+13 by omega,
    show (22:Int)-6*↑(3*(66*j)+1:Nat)=9-1188*(j:Int)- -7 by omega]

theorem observe (j : Nat) :
    let x := row p a b tail
    let y := Penta.Tern.frame (run x 17) (66*j)
    let z := Penta.Tern.frame y 12
    let v := run x (2574*j+13) (9-1188*(j:Int))
    let q := phase p (base p a b tail) b j
    Dark y ∧ z (-1)=v ∧ z 2=q ∧
      (∀i,0<i → i<54 → Penta.Tern.pin z i=false) ∧
      ∀k,k<9 → Penta.Tern.lamp z (6*k+2)=Radix.output (p j) (mk v q) k ∧
        Penta.Tern.lamp z (6*k+3)=Radix.flag (p j) (mk v q) k := by
  have e := (epoch p a b tail j).admit 0
  have t := Door.pins e.1
  rw [(by decide : ∀a b,front (mk a b)=a),(by decide : ∀a b,rear (mk a b)=b)] at t
  have d : run (row p a b tail) 17=film (base p a b tail) := by
    funext i;rw [row,shifted,film,DrumMirror.Rail.shift]
  dsimp only
  rw [d,←place,←place,←site]
  exact ⟨e.2,t.1,t.2,(Radix.runSlot e.1).2⟩

theorem periodic (d : Nat) (hd : 0<d) (cycle : ∀j,p (j+d)=p j) :
    eventuallyRepeats (row p a b tail) := by
  have same (j m : Nat) : Supply.tape (program p) (j+d) m=Supply.tape (program p) j m := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [Supply.tape,Supply.tape,show j+d+1=j+1+d by omega,ih]
      simp only [program,cycle]
  apply half_period (2574*d) 0 (3762*d) (-7-3762*(d:Int)) (by omega)
  intro i l
  let k := i+7+3762*(d:Int)
  have neg : k<0 := by unfold k;omega
  have r (j : Nat) : stepBy (base p a b tail) (66*j) k=Supply.west (program p) j k :=
    (epoch p a b tail j (-k).toNat).tape k
      (by have z := Supply.enough _ (positive p) j (-k).toNat;omega) neg
  have z := r (0+d)
  have w := r 0
  rw [Supply.west,same 0] at z
  rw [Supply.west] at w
  have t := z.trans w.symm
  rw [Nat.zero_add,stepBy,frame,Nat.mul_zero,stepBy_zero] at t
  rw [Ruler.frame,Ruler.frame,row,shifted,shifted,
    show 2574*d=13*(3*(66*d)) by omega,
    show i+↑(13*(3*(66*d)):Nat)- -7=k-6*↑(3*(66*d):Nat) by unfold k;omega,
    show i+↑(3762*d:Nat)+↑(0:Nat)- -7=k by unfold k;omega]
  exact t

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Nine
