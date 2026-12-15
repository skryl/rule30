import Rule30.CompassBellState
import Rule30.CompassPulseEncoding
import Rule30.QuickTimedCode

/-!
A finite self-delimiting header with a total inverse. The inverse
on arbitrary numbers is total by assigning a default to malformed
tables. No such case occurs in an installed run.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Bell
open Pulse (Word pack parse parsed)
open Plan (Target)
open Quick.Priority.Timed (job unpack unpack_job)

def number : Word → Nat
  | [] => 0
  | b::w => 2*number w+b.toNat+1

def bits (n : Nat) : Word :=
  if h : n=0 then []
  else decide ((n-1)%2=1) :: bits ((n-1)/2)
termination_by n
decreasing_by omega

theorem bitString (w : Word) : bits (number w)=w := by
  induction w with
  | nil => rw [number,bits,dif_pos rfl]
  | cons b w ih =>
    rw [number,bits,dif_neg (by omega),show (2*number w+b.toNat+1-1)/2=number w by
      cases b <;> simp [Bool.toNat] <;> omega,ih]
    cases b <;> simp <;> omega

def rows : List Word → Word
  | [] => []
  | w::u => pack w (rows u)

def field (d : Word) : Nat → Word
  | 0 => (parse d).1
  | n+1 => field (parse d).2 n

theorem picked (l : List Word) (i : Nat) (h : i<l.length) : field (rows l) i=l[i] := by
  induction l generalizing i with
  | nil => contradiction
  | cons w u ih =>
    cases i with
    | zero => rw [rows,field,parsed];rfl
    | succ i =>
      rw [rows,field,parsed]
      exact ih i (by simpa using h)

def make (n a k : Nat) (r : Fin n → Word) : Target :=
  if h : a<n ∧ 2≤k ∧ ∀ i, (r i).length≤k then
    ⟨⟨n,Nat.lt_of_le_of_lt (Nat.zero_le _) h.1,r⟩,⟨a,h.1⟩,k,h.2.1,h.2.2⟩
  else Plan.pilot

theorem assembled (p : Target) :
    make p.prog.size p.mark.val p.width p.prog.rules=p := by
  rw [make,dif_pos ⟨p.mark.isLt,p.expands,p.fits⟩]

def format (p : Target) :=
  job p.prog.size (job p.mark.val (job p.width (rows (List.ofFn p.prog.rules))))

def program (p : Target) := number (format p)

def load (d : Word) : Target :=
  let u := unpack d
  let a := unpack u.2
  let k := unpack a.2
  make u.1 a.1 k.1 (fun i => field k.2 i.val)

def decoder (z : Nat) := load (bits z)

theorem loaded (p : Target) : load (format p)=p := by
  rw [load,format,unpack_job]
  simp only [unpack_job]
  have r : (fun i : Fin p.prog.size => field (rows (List.ofFn p.prog.rules)) i.val)=
      p.prog.rules := by
    funext i
    rw [picked _ _ (by simp),List.getElem_ofFn]
  rw [r,assembled]

theorem compiled (p : Target) : decoder (program p)=p := by
  rw [decoder,program,bitString,loaded]

end Rule30.Rotor.Front.Pair.Compass.Bell
