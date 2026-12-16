import Rule30.DrumLatchTrace

/-! A single source is available on n+1 occasions. Its value reaches
one pin 4+5n blocks after the first occasion. The intervening Tern pins
are all low. -/
namespace Rule30.DrumLatch
open DrumMirror.Rail (Held copies)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def lag (n : Nat) := 5*n+4
def period (n : Nat) := 5*n+8
def schedule (n : Nat) := copies wait n++send
def past : Nat → List Nat
  | 0 => sendTail
  | n+1 => waitTail++schedule n

def pins (n : Nat) (b : Bool) := List.replicate (lag n) false++[b,false,false,false]
def laterPins (n : Nat) (b : Bool) := List.replicate (5*n+3) false++[b,false,false,false]

variable {x : Row} {ys : List Nat} {b : Bool} {n k : Nat}

theorem Path.concat {a c d : Nat} {qs ps : List Nat} {u v : List Bool}
    (h : Path qs u a c) (g : Path ps v c d) : Path (qs++ps) (u++v) a d := by
  intro x ys z
  rw [List.append_assoc] at z
  obtain ⟨r,s⟩ := h z
  obtain ⟨w,t⟩ := g s
  rw [List.length_append,add]
  exact ⟨r.append w,t⟩

theorem grow (n : Nat) : schedule (n+1)=wait++schedule n := by
  rw [schedule,copies,List.append_assoc,schedule]

theorem leading (n : Nat) : schedule n=cmd 0++past n := by
  cases n with
  | zero => rfl
  | succ n => rw [grow,wait,List.append_assoc,past]

theorem total (n : Nat) : (schedule n).length=3*period n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [grow,List.length_append,ih,show wait.length=15 by rfl]
    unfold period
    omega

theorem size (n : Nat) (b : Bool) : (pins n b).length=period n := by
  simp [pins,period,lag]

theorem remaining (n : Nat) (b : Bool) : (laterPins n b).length=5*n+7 := by
  simp [laterPins]

theorem travel (n : Nat) (b : Bool) :
    Path (schedule n) (pins n b) (source 0 b) (source 0 (!b)) := by
  induction n with
  | zero => exact sendBlock b
  | succ n ih =>
    have a : pins (n+1) b=List.replicate 5 false++pins n b := by
      rw [pins,pins,show lag (n+1)=lag n+5 by unfold lag;omega]
      rfl
    rw [grow,a]
    exact (waitBlock b).concat ih

theorem rest (n : Nat) (b : Bool) :
    Path (past n) (laterPins n b) (source 1 b) (source 0 (!b)) := by
  cases n with
  | zero => exact sendEnd b
  | succ n =>
    have a : laterPins (n+1) b=List.replicate 4 false++pins n b := by
      rw [laterPins,pins,show 5*(n+1)+3=lag n+4 by unfold lag;omega]
      rfl
    rw [past,a]
    exact (waitEnd b).concat (travel n b)

theorem before (h : Held x (schedule n++ys) 11 (source 0 b)) (l : k≤n) :
    Held (advance x (5*k)) (schedule (n-k)++ys) 11 (source 0 b) := by
  induction k generalizing n x with
  | zero => exact h
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [grow,List.append_assoc] at h
      have g := (waitBlock b h).2
      rw [show (List.replicate 5 false).length=5 by rfl] at g
      rw [show 5*(k+1)=5+5*k by omega,add,Nat.succ_sub_succ_eq_sub]
      exact ih g (by omega)

theorem beginAt (h : Held x (schedule n++ys) 11 (source 0 b)) :
    light x=b := by
  rw [leading,List.append_assoc] at h
  exact emit h

theorem altered (h : Held x (schedule n++ys) 11 (source 0 b)) :
    Trace (reverse x) (laterPins n (!b)) ∧
    Held (advance (reverse x) (5*n+7)) ys 11 (source 0 b) := by
  rw [leading,List.append_assoc] at h
  have u := rest n (!b) (swap h)
  rw [remaining,Bool.not_not] at u
  exact u

theorem entry (n : Nat) (b : Bool) (i : Nat) (l : i<(pins n b).length) :
    (pins n b)[i]=(if i=lag n then b else false) := by
  by_cases h : i<lag n
  · simp [pins,List.getElem_append_left,List.getElem_replicate,h,show i≠lag n by omega]
  rw [size] at l
  have z : i-lag n<4 := by unfold period lag at *;omega
  have u : (List.replicate (lag n) false).length≤i := by rw [List.length_replicate];omega
  simp only [pins,List.getElem_append_right u,List.length_replicate]
  split
  · subst i;simp
  rcases (by omega : i-lag n=1 ∨ i-lag n=2 ∨ i-lag n=3) with e|e|e <;> simp [e]

theorem atArrival (h : Trace x (laterPins n b)) :
    tap (advance x (5*n+3))=b := by
  have t := (h.get (5*n+3) (by rw [remaining];omega)).1
  simpa [laterPins,List.getElem_append_right] using t

end Rule30.DrumLatch
