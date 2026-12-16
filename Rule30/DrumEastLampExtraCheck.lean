import Rule30.DrumEastLampExtraTable

/-! Four extra ways to use the same input pin. They enlarge the
available pairs of truth tables while preserving the second bit B.
The first instruction writes parity. The second can discard A even
when the other branch is a permutation. -/
namespace Rule30.DrumEast.Lamp.Branch.Extra
open Recurrent (frame frame_add)
open DrumMirror.Rail (Held check)
open Roll (plain safePlain)
open Two.Feedback.Control.Dense (safe)
open Stream (left hand arrived)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

def output (a b d : Bool) : Kind → Bool
  | 0 => xor (xor a b) d
  | 1 => if d then !b else a
  | 2 => if d then !(a || b) else a
  | 3 => if d then !(a && b) else !(a || b)
  | ⟨_+4,_⟩ => by omega

def finish (k : Kind) (f : Bool) := path f k++plain 244
def after (k : Kind) (f : Bool) := finish k f++plain 81

theorem length : ∀k f,(finish k f).length=249 := by decide +kernel

theorem protectedFinish (k : Kind) (f : Bool) : (finish k f).all safe=true := by
  have e : ∀v i,(path v i).all safe=true := by decide +kernel
  rw [finish,List.all_append,e,safePlain];rfl

abbrev Valid (k : Kind) (f a : Bool) := ∀ b c,
    let z := output a b (xor c f) k
    check (size b z) (port b z) (finish k f)
      (Gate.unpack 249 720 (trace f k a b c)) 720 (hand a b c)=true

-- Keep the peak kernel working set small by checking four outcomes at once.
private theorem packet00 : Valid 0 false false := by decide +kernel
private theorem packet01 : Valid 0 false true := by decide +kernel
private theorem packet02 : Valid 0 true false := by decide +kernel
private theorem packet03 : Valid 0 true true := by decide +kernel
private theorem packet10 : Valid 1 false false := by decide +kernel
private theorem packet11 : Valid 1 false true := by decide +kernel
private theorem packet12 : Valid 1 true false := by decide +kernel
private theorem packet13 : Valid 1 true true := by decide +kernel
private theorem packet20 : Valid 2 false false := by decide +kernel
private theorem packet21 : Valid 2 false true := by decide +kernel
private theorem packet22 : Valid 2 true false := by decide +kernel
private theorem packet23 : Valid 2 true true := by decide +kernel
private theorem packet30 : Valid 3 false false := by decide +kernel
private theorem packet31 : Valid 3 false true := by decide +kernel
private theorem packet32 : Valid 3 true false := by decide +kernel
private theorem packet33 : Valid 3 true true := by decide +kernel

theorem valid : ∀k f a, Valid k f a
  | 0,false,false => packet00
  | 0,false,true => packet01
  | 0,true,false => packet02
  | 0,true,true => packet03
  | 1,false,false => packet10
  | 1,false,true => packet11
  | 1,true,false => packet12
  | 1,true,true => packet13
  | 2,false,false => packet20
  | 2,false,true => packet21
  | 2,true,false => packet22
  | 2,true,true => packet23
  | 3,false,false => packet30
  | 3,false,true => packet31
  | 3,true,false => packet32
  | 3,true,true => packet33
  | ⟨_+4,_⟩,_,_ => by omega

variable {x : Row} {ys : List Nat} {a b c f : Bool} {k : Kind}

theorem transfer (h : Held x (after k f++ys) 720 (hand a b c)) :
    let z := output a b (xor c f) k
    frame x 249 517=z ∧ Held (frame x 330) ys 690 (wide b z) := by
  rw [after,List.append_assoc] at h
  obtain ⟨p,u⟩ := release (h.pass (protectedFinish k f) (valid k f a b c))
  rw [← frame_add,length] at u
  rw [length] at p
  exact ⟨p,u⟩

theorem slot (h : Held x ((left c++after k f)++ys) 690 (wide a b)) :
    let z := output a b (xor c f) k
    run (frame x 51) 8 11=a ∧ frame x 330 11=c ∧ frame x 579 517=z ∧
    Held (frame x 660) ys 690 (wide b z) := by
  rw [List.append_assoc] at h
  obtain ⟨e,l,u⟩ := arrived h
  obtain ⟨p,g⟩ := transfer u
  rw [← frame_add] at p g
  exact ⟨e,l,p,g⟩

end Rule30.DrumEast.Lamp.Branch.Extra
