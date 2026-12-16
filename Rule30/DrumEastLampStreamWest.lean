import Rule30.DrumEastLampStreamQueue

/-! The pending western stream has a sparse readout at a single time.
One sample per future arrival suffices. The XOR correction at each one
depends on the earlier arrivals and the agreed schedule of waits. -/
namespace Rule30.DrumEast.Lamp.Stream
open DrumMirror.Rail (code copies)
open DrumMirror.Rail.Infinite (untouched fill_agree)
open Two.Feedback.Control.Dense (cmd)
open Routing.Op (Pins)
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 4000000

private def Pair (n : Nat) (x y : Row) :=
  Pins x n y ∧ x (-(n:Int)-1)≠y (-(n:Int)-1)

/-- Preserve the first difference when loading one earlier command. -/
private theorem push {n m : Nat} {x y : Row} (h : Pair n x y) (l : n+1≤m) (q : Nat) :
    Pair (n+19) ((cmd q).fill x m) ((cmd q).fill y m) := by
  have a := fill_agree (cmd q) h.1
  constructor
  · intro i lo hi
    rw [untouched (cmd q) x (k:=n) (by omega) i
          (by change -(19:Int)-n≤i;omega),
        untouched (cmd q) y (k:=n) (by omega) i
          (by change -(19:Int)-n≤i;omega),a]
  rw [untouched (cmd q) x l _ (by change -(19:Int)-↑(n+1:Nat)≤_;omega),
      untouched (cmd q) y l _ (by change -(19:Int)-↑(n+1:Nat)≤_;omega),
      show -↑(n+19:Nat)-1=-(n:Int)-1-(cmd q).width by unfold cmd;simp;omega]
  simp only [Routing.Op.fill,if_true,a]
  intro e
  exact h.2 (Bool.xor_right_inj.mp e)

private theorem paired (qs : List Nat) :
    Pair (7+19*qs.length) (code (qs++[input false])) (code (qs++[input true])) := by
  induction qs with
  | nil =>
    constructor
    · intro i lo hi
      change -(7:Int)≤i at lo
      have e : ∀k : Fin 7, code [input false] (-1-k.val)=code [input true] (-1-k.val) := by
        decide +kernel
      let k : Fin 7 := ⟨(-1-i).toNat,by omega⟩
      rw [show i = -1-(k.val:Int) by change i = -1-↑((-1-i).toNat);omega]
      exact e k
    decide +kernel
  | cons q qs ih =>
    rw [List.length_cons,List.cons_append,List.cons_append,code,code,
      List.length_append,List.length_append,List.length_singleton,List.length_singleton,
      show 7+19*(qs.length+1)=7+19*qs.length+19 by omega]
    exact push ih (by omega) q

/-- The incoming pin is on the rightmost ray of this original cell. -/
def source (qs : List Nat) : Int := 11-19*((qs.length:Int)+330)

def sign (qs : List Nat) := code (qs++left false) (source qs)

theorem sourceBit (qs : List Nat) (c : Bool) :
    code (qs++left c) (source qs)=xor c (sign qs) := by
  cases c with
  | false => exact (Bool.false_xor _).symm
  | true =>
    let pre := approach++153202::Gate.stem
    have l : pre.length=329 := by rfl
    have e := (paired (qs++pre)).2
    rw [show -↑(7+19*(qs++pre).length:Nat)-1=source qs by
      rw [List.length_append,l,source];omega] at e
    rw [show qs++left true=(qs++pre)++[input true] by
        simp only [left,pre,List.append_assoc,List.cons_append],
      sign,show qs++left false=(qs++pre)++[input false] by
        simp only [left,pre,List.append_assoc,List.cons_append]]
    exact (show ∀u v : Bool,u≠v → v=xor true u by decide) _ _ e

theorem eastOfSource (qs : List Nat) (c d : Bool) (i : Int) (lo : source qs<i) (hi : i<0) :
    code (qs++left c) i=code (qs++left d) i := by
  let pre := approach++153202::Gate.stem
  have l : pre.length=329 := by rfl
  have e := (paired (qs++pre)).1 i (by
    rw [List.length_append,l];unfold source at lo;omega) hi
  have h (b : Bool) : qs++left b=(qs++pre)++[input b] := by
    simp only [left,pre,List.append_assoc,List.cons_append]
  rw [h,h]
  cases c <;> cases d
  · rfl
  · exact e
  · exact e.symm
  rfl

private def before (v : Nat) := right++(Gate.waitFor v++(approach++153202::Gate.stem))

private theorem spanEq (v : Nat) (c : Bool) : span v c=before v++[input c] := by
  simp only [span,before,left,List.append_assoc,List.cons_append]

theorem waitLength (n : Nat) : (copies Gate.hold n).length=100*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,List.length_append,ih,show Gate.hold.length=100 by rfl]
    omega

theorem spanLength (v : Nat) (d : Bool) : (span v d).length=660+300*v := by
  rw [span,List.length_append,List.length_append,Gate.waitFor,waitLength,
    show right.length=330 by rfl,show (left d).length=330 by rfl]
  omega

variable (s : Nat → Bool) (w : Nat → Nat) (j k : Nat)

theorem lineLength : (line s w j k).length=elapsed w j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [line,List.length_append,spanLength,ih,elapsed]

theorem lineLast :
    line s w j (k+1)=line s w j k++span (w (j+k)) (s (j+k)) := by
  induction k generalizing j with
  | zero => simp [line]
  | succ k ih =>
    rw [line,ih,line,List.append_assoc,show j+1+k=j+(k+1) by omega]

theorem lineSame {d : Nat → Bool} (e : ∀i,i<k → s (j+i)=d (j+i)) :
    line s w j k=line d w j k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [lineLast,lineLast,e _ (by omega),ih (fun i l => e i (by omega))]

def ray (w : Nat → Nat) (j k : Nat) : Int := 11-19*(elapsed w j (k+1):Int)

def correction (s : Nat → Bool) (w : Nat → Nat) (j k : Nat) :=
  code (line s w j k++span (w (j+k)) false) (ray w j k)

private theorem pairBit :
    code (line s w j k++span (w (j+k)) false) (ray w j k)≠
    code (line s w j k++span (w (j+k)) true) (ray w j k) := by
  let qs := line s w j k++before (w (j+k))
  have len := lineLength s w j (k+1)
  rw [lineLast,spanEq,← List.append_assoc,List.length_append,List.length_singleton] at len
  rw [spanEq,spanEq,← List.append_assoc,← List.append_assoc,
    show ray w j k= -↑(7+19*qs.length:Nat)-1 by unfold ray qs;omega]
  exact (paired qs).2

/-- Iterate from short to long prefixes using only the physical samples
and the pause schedule. The unknown stream is absent from the decoder. -/
def scan (x : Row) (w : Nat → Nat) (j : Nat) : Nat → (Nat → Bool)
  | 0 => fun _ => false
  | k+1 =>
    let d := scan x w j k
    fun i => if i=j+k then xor (x (ray w j k)) (correction d w j k) else d i

def readWest (x : Row) (w : Nat → Nat) (j k : Nat) := scan x w j (k+1) (j+k)

section
variable {s : Nat → Bool} {w : Nat → Nat} {j : Nat} {x : Row} {a b c : Bool}

theorem Pending.raw (h : Pending s w j x a b c) (k : Nat) :
    x (ray w j k)=xor (s (j+k)) (correction s w j k) := by
  have t := (h (k+1)).tape (ray w j k)
    (by rw [lineLength];unfold ray;omega) (by unfold ray;rw [elapsed];omega)
  rw [lineLast] at t
  rw [t,correction]
  cases e : s (j+k) with
  | false => exact (Bool.false_xor _).symm
  | true =>
    have d := pairBit s w j k
    exact (show ∀u v : Bool,u≠v → v=xor true u by decide) _ _ d

theorem Pending.scan (h : Pending s w j x a b c) (k : Nat) :
    ∀i,i<k → Stream.scan x w j k (j+i)=s (j+i) := by
  induction k with
  | zero => intro i l;omega
  | succ k ih =>
    intro i l
    rw [Stream.scan]
    dsimp only
    by_cases e : i=k
    · subst i
      rw [if_pos rfl,h.raw,correction,correction,lineSame _ _ _ _ ih]
      exact (show ∀u v : Bool,xor (xor u v) v=u by decide) _ _
    rw [if_neg (by omega)]
    exact ih i (by omega)

theorem Pending.readWest (h : Pending s w j x a b c) (k : Nat) :
    Stream.readWest x w j k=s (j+k) :=
  h.scan (k+1) k (by omega)

end

end Rule30.DrumEast.Lamp.Stream
