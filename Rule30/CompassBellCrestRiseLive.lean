import Rule30.CompassBellCrestRiseBits

/-!
On every live pass the signed weight equals 5^d times the
difference of the two initial populations with d low bits
removed. Thus only the current pair of digits can mark.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
open Pulse (Word)
open Aligned (frame Before First)
open Dial (Stream Equal Live Fault test)

def current (w : Word) := frame target (target.start (seed w))
def Ready (w : Word) := Before target (target.start (seed w))
def FirstPass (w : Word) := First target (target.start (seed w))

variable {w : Word} {d : Nat}

theorem checkpoint (h : Ready w d) :
    ∃ u,Holds (current w d) u ∧ weight u=5^d*balance w d ∧
      2^d*w.length≤u.length ∧ u.length≤3^d*w.length := by
  induction d with
  | zero =>
    refine ⟨w,initial _,?_,?_,?_⟩ <;> simp [balance,weight]
  | succ d ih =>
    obtain ⟨u,b,e,l,r⟩ := ih (fun i v => h i (by omega))
    have g := h d (by omega)
    have a := next b g
    have p := mt (weightTest b).mpr g
    rw [e,remains] at p
    have t := divided w d ((same w d).mpr (by omega))
    have z := growth false u
    rw [show current w (d+1)=target.advance (current w d) from Aligned.more ..]
    refine ⟨_,a.1,?_,?_,?_⟩
    · have v := a.2
      rw [e,t,Int.mul_left_comm ((5:Int)^d) 2,
        show ∀ x : Int,5*(2*x)=2*(5*x) from fun x => by omega,
        ←Int.mul_assoc 5,←Int.pow_succ'] at v
      omega
    · rw [Nat.pow_succ',Nat.mul_assoc];omega
    rw [Nat.pow_succ',Nat.mul_assoc];omega

theorem growing (h : Ready w d) :
    3*(2^d*w.length)+6≤(Plan.erase (current w d).cells).length ∧
    (Plan.erase (current w d).cells).length≤3*(3^d*w.length)+6 := by
  obtain ⟨u,b,_,l,r⟩ := checkpoint h
  rw [b.2,length];omega

theorem compare (h : Ready w d) : Equal (table w) d ↔ ¬target.reports (current w d) := by
  obtain ⟨_,b,e,_⟩ := checkpoint h
  rw [same,weightTest b,e,remains]
  omega

theorem before : Live (table w) d ↔ Ready w d := by
  constructor
  · intro h
    induction d with
    | zero => exact fun i l => by omega
    | succ d ih =>
      have e := ih h.prior
      exact Aligned.Before.next e ((compare e).mp (h d (by omega)))
  intro h i l
  exact (compare (w:=w) (d:=i) (fun j g => h j (by omega))).mpr (h i l)

theorem first : Fault (table w) d ↔ FirstPass w d := by
  change Live (table w) d ∧ ¬Equal (table w) d ↔ Ready w d ∧ target.reports (current w d)
  rw [before]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨h,Classical.byContradiction (mt (compare h).mpr g)⟩
  rintro ⟨h,g⟩
  exact ⟨h,fun e => (compare h).mp e g⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
