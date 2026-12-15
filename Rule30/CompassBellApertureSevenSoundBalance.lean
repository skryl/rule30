import Rule30.CompassBellApertureSevenSoundFrameFamily
import Rule30.WatchHeadCanalLayersReport

/-! A literal balanced parity tape. A bit chooses how many of
eight generated zeros occur before the deciding one. Its complement
writes the rest after that one. Every input has the same length
and the same total number of commands at fixed data length. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Balance
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch
open Parity (group zeros writes middle Span join out block parity)
open SparseTag (Bits)

def back : Bits → Bits
  | [] => group false false++group false false
  | a::w => group (!a) false++group false false++back w

def rest : Bits → Nat
  | [] => 2
  | a::w => (2+2*(!a).toNat)+rest w

def loads : Bits → Nat
  | [] => 2
  | a::w => (2+(!a).toNat)+loads w

def tape (w : Bits) := Parity.tape w++back w
def mid (w : Bits) := middle w++List.replicate (rest w) false
def raw (d : Nat) (w : Bits) := Parity.Layers.stack d (tape w)

variable (w : Bits)

theorem counts :
    (back w).length=8*w.length+8 ∧ zeros w+1+rest w=8*w.length+4 ∧
    writes w+loads w=6*w.length+4 := by
  induction w with
  | nil => decide
  | cons a w ih =>
    cases a <;> simp [back,group,zeros,writes,rest,loads] <;> omega

theorem width : (tape w).length=16*w.length+12 := by
  rw [tape,List.length_append,Parity.width,(counts w).1]
  omega

theorem generated : (mid w).length=8*w.length+4 := by
  simp only [mid,middle,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  exact (counts w).2.1

private theorem rep (a b : Nat) : List.replicate (a+b) false=
    List.replicate a false++List.replicate b false := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ (n:=a),List.cons_append]

theorem tail (v : Bits) :
    Span (Parity.initial (back w++v)) (back w).length
      (Parity.initial (v++List.replicate (rest w) false)) (loads w) := by
  induction w generalizing v with
  | nil =>
    have a := block false false (group false false++v)
    have b := block false false (v++out false false)
    rw [List.append_assoc] at a
    have z := join a b
    rw [List.append_assoc v] at z
    exact z
  | cons a w ih =>
    let r := back w++v
    have p := block (!a) false (group false false++r)
    have q := block false false (r++out (!a) false)
    rw [List.append_assoc] at p
    have x := join p q
    have b := ih (v++out (!a) false++out false false)
    have e : Parity.initial (r++out (!a) false++out false false)=
        Parity.initial (back w++(v++out (!a) false++out false false)) := by
      simp [r,List.append_assoc]
    rw [e] at x
    have d := join x b
    have o : out (!a) false++out false false=List.replicate (2+2*(!a).toNat) false := by
      cases a <;> rfl
    rw [List.append_assoc v,o, List.append_assoc v,←rep] at d
    rw [show 1+(!a).toNat+false.toNat+(1+false.toNat+false.toNat)+loads w=loads (a::w)
      by rw [loads];simp;omega] at d
    rw [back,List.length_append,List.append_assoc]
    exact d

theorem generation :
    Span (Parity.initial (tape w)) (tape w).length (Parity.initial (mid w)) (6*w.length+4) := by
  rw [tape,List.length_append,←(counts w).2.2]
  exact join (Parity.generation w (back w)) (tail w (middle w))

end Rule30.Watched.Control.Seven.Edge.Sound.Balance
