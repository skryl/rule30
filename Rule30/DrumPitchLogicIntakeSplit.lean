import Rule30.DrumPitchLogicIntakeWindow

/-! Split a quiet transfer at a block boundary. At the split the
remaining checks depend on just 20 cells plus seven per remaining
command. This lets many short suffixes share a long certificate. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Window
open DrumMirror.Rail (bump plug)
open Packet Plan.Packed
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private def Equal (n x y : Nat) := ∀i,i<n → x.testBit i=y.testBit i

private theorem Equal.of_agree {n x y : Nat} (h : agree n x y=true) : Equal n x y := by
  intro i l
  have e := congrArg (fun r => Nat.testBit r i) (beq_iff_eq.mp h)
  simpa [Nat.testBit_and,l] using e

private theorem Equal.clip {n x y : Nat} (h : Equal n x y) :
    x &&& ones n=y &&& ones n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases t : i<n
  · simp [Nat.testBit_and,t,h i t]
  simp [Nat.testBit_and,t]

private theorem Equal.evolved {n x y m : Nat} (h : Equal n x y)
    (t : Nat) (r : m+2*t≤n) : Equal m (evolve x t) (evolve y t) := by
  let z : Row := fun i => x.testBit i.toNat
  have p : Has z 0 n x := by intro i _;simp [z]
  have q : Has z 0 n y := fun i l => (h i l).symm.trans (p i l)
  exact fun i l => (p.after t r i l).trans (q.after t r i l).symm

private theorem Equal.turn {n x y m : Nat} (h : Equal n x y) (q : Nat) (r : m+7≤n) :
    Equal m (bump q x none) (bump q y none) := by
  have e : Equal (19+n) (join 1 19 q x) (join 1 19 q y) := by
    intro i l
    by_cases f : i<19
    · simp [join,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.not_le.mpr f]
    simp [join,Nat.testBit_or,Nat.testBit_shiftLeft,h (i-19) (by omega)]
  exact (e.evolved (m:=m+10) 8 (by omega)).evolved 5 (by omega)

private theorem compatible {u : Data} {n k x y : Nat} {qs : List Nat}
    (l : qs.length=3*n) (h : Equal (20+21*n) x y) :
    check u k qs x=check u k qs y := by
  induction n generalizing k x y qs with
  | zero =>
    rw [Nat.mul_zero,List.length_eq_zero_iff] at l
    subst qs
    rw [check,check,agree,agree,show x &&& ones 20=y &&& ones 20 from h.clip]
  | succ n ih =>
    obtain _ | ⟨a,qs⟩ := qs
    · rw [List.length_nil] at l;omega
    obtain _ | ⟨b,qs⟩ := qs
    · rw [List.length_cons,List.length_nil] at l;omega
    obtain _ | ⟨c,qs⟩ := qs
    · rw [List.length_cons,List.length_cons,List.length_nil] at l;omega
    simp only [List.length_cons] at l
    have e := h.turn (m:=34+21*n) a (by omega)
    have w := e.turn (m:=27+21*n) b (by omega)
    have v := w.turn (m:=20+21*n) c (by omega)
    rw [check,check,e.evolved (m:=9) 4 (by omega) 8 (by decide),
      e.evolved (m:=1) 12 (by omega) 0 (by decide),ih (by omega) v]

def segment (width endWord : Nat) : Nat → List Nat → Nat → Bool
  | _,[],z => agree width z endWord
  | k,a::b::c::qs,z =>
    let y := bump a z none
    !(evolve y 4).testBit 8 && (!watch k || !(evolve y 12).testBit 0) &&
      segment width endWord (k+1) qs (bump c (bump b y none) none)
  | _,_,_ => false

theorem append {u : Data} {m n k x y : Nat} {qs ys : List Nat}
    (l : qs.length=3*m) (r : ys.length=3*n)
    (p : segment (20+21*n) y k qs x=true) (q : check u (k+m) ys y=true) :
    check u k (qs++ys) x=true := by
  induction m generalizing k qs x with
  | zero =>
    rw [Nat.mul_zero,List.length_eq_zero_iff] at l
    subst qs
    rw [segment] at p
    rw [Nat.add_zero] at q
    rw [List.nil_append,compatible r (Equal.of_agree p),q]
  | succ m ih =>
    obtain _ | ⟨a,qs⟩ := qs
    · rw [List.length_nil] at l;omega
    obtain _ | ⟨b,qs⟩ := qs
    · rw [List.length_cons,List.length_nil] at l;omega
    obtain _ | ⟨c,qs⟩ := qs
    · rw [List.length_cons,List.length_cons,List.length_nil] at l;omega
    simp only [List.length_cons] at l
    rw [segment,Bool.and_eq_true] at p
    rw [show k+(m+1)=k+1+m by omega] at q
    rw [List.cons_append,List.cons_append,List.cons_append,check,Bool.and_eq_true]
    exact ⟨p.1,ih (by omega) p.2 q⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Window
