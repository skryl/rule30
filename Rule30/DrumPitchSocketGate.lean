import Rule30.DrumPitchSocketBlock

/-! Two independent writable bits. The status light at +4 may reflect the earlier pair. Neither choice of this light constrains the replacement data. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open DrumMirror.Rail (Tape)
open EdgeTrain (put edit)
open Stride

def status (u : Data) := !(front u && rear u)
def count (z : Bool) := if z then 33 else 34
def payload (z : Bool) (u : Data) :=
  (if z then 0x1b7bf872d else 0x2b7bf872d)+2^27*(front u).toNat+2^30*(rear u).toNat
def patch (x : Row) (v : Data) := put (put x (-1) (front v)) 2 (rear v)
def beginAt (u : Data) := index 0 u 0
def landing (u : Data) := (spec (beginAt u)).output
def width (z : Bool) (u : Data) := [23,23,22,21,20,20,21,19][4*z.toNat+u.val]!
def guard (z : Bool) (u : Data) : DrumMirror.Rail.Bounds :=
  [[(24,"33313")],[(23,"33331")],[(22,"1133113")],[(20,"33133")],
   [(20,"33331")],[(22,"33331")],[(21,"33313")],[(20,"33133")]][4*z.toNat+u.val]!

structure Door (x : Row) (ys : List Nat) (u : Data) : Prop where
  tape : Tape (jump x) (153202::ys)
  data : ∃z,Has x (-28) (count z) (payload z u)

theorem contact : ∀u,count (status u)≤(spec (beginAt u)).n ∧
    agree (count (status u)) (early (beginAt u)) (payload (status u) u)=true :=
  by decide +kernel

theorem visible : ∀z u,33≤count z ∧ (payload z u).testBit 27=front u ∧
    (payload z u).testBit 30=rear u ∧ (payload z u).testBit 32=z := by decide +kernel

theorem patched : ∀z u v,EdgeTrain.edit (EdgeTrain.edit (payload z u) 27 (front v)) 30 (rear v)=payload z v :=
  by decide +kernel

theorem passage : ∀z u,
    checkSteps (evolve (payload z u) 9) (width z u) (count z) (payload z u)
      (Stride.parse "333")=true ∧
    check 20 (landing u) [153202] (guard z u) (width z u) (evolve (payload z u) 9)=true :=
  by decide +kernel

variable {x y : Row} {u : Data} {ys : List Nat}

theorem openGate (h : Held x (seq (beginAt u)++ys) 20 (spec (beginAt u)).input) :
    Door (film x) ys u ∧ film x 4=status u := by
  have a := (short h).replace (contact u).1 (contact u).2
  have t := visible (status u) u
  exact ⟨⟨(halfBlock h).2,_,a⟩,(a 32 t.1).symm.trans t.2.2.2⟩

theorem Door.pins (h : Door x ys u) : x (-1)=front u ∧ x 2=rear u := by
  obtain ⟨z,a⟩ := h.data
  have t := visible z u
  exact ⟨(a 27 (by omega)).symm.trans t.2.1,(a 30 (by omega)).symm.trans t.2.2.1⟩

theorem westFixed (h : Tape (jump x) ys) (e : ∀i,i< -1 → y i=x i) : Tape (jump y) ys := by
  intro i lo hi
  refine Eq.trans ?_ (h i lo hi)
  unfold jump shift
  apply light_cone
  intro j _ high
  exact e j (by omega)

theorem Door.write (h : Door x ys u) (v : Data) : Door (patch x v) ys v := by
  constructor
  · apply westFixed h.tape
    intro i l
    rw [patch,put,if_neg (by omega),put,if_neg (by omega)]
  obtain ⟨z,a⟩ := h.data
  have b := DrumMirror.replace (DrumMirror.replace a 27 (front v)) 30 (rear v)
  rw [patched] at b
  exact ⟨z,b⟩

theorem Door.free (h : Door x ys 0) (s : x 4=true) (e : ∀i,i<5 → y i=x i) :
    Door y ys 0 := by
  refine ⟨westFixed h.tape (fun i l => e i (by omega)),?_⟩
  obtain ⟨z,a⟩ := h.data
  have t := visible z 0
  have eq : z=true := t.2.2.2.symm.trans ((a 32 t.1).trans s)
  subst z
  refine ⟨true,?_⟩
  intro i hi
  change i<33 at hi
  rw [e _ (by omega)]
  exact a i hi

theorem Door.release (h : Door x ys u) :
    Held (Socket.release x) ys 20 (landing u) := by
  obtain ⟨z,a⟩ := h.data
  have b := Stride.sound a (passage z u).1
  rw [show elapsed (Stride.parse "333")=9 by rfl] at b
  have r : Held (jump x) ([153202]++ys) (width z u) (evolve (payload z u) 9) := by
    refine ⟨h.tape,?_⟩
    intro i hi
    rw [b _ hi,jump,shift]
    congr 1
    omega
  have d := r.pass (show [153202].all safe=true by rw [List.all_cons,Carry.single];rfl) (passage z u).2
  rw [show [153202].length=1 by rfl,lastTurn] at d
  exact d

end Rule30.DrumPitch.Carry.Duplex.Socket
