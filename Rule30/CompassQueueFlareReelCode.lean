import Rule30.CompassQueueFlareReelOutcome

/-! The same finite encoding with period 143 on both sides is used for every width. It copies each second source symbol literally, whether or not any other slot is high. The alarm predicate reads only the two most recent values at site 2. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def collect : Word → Word
  | _::b::rest => b::collect rest
  | _ => []

def code : Encoding where
  left := Spool.code.left
  right := Spool.code.right
  start _ := 26
  data w := List.ofFn fun i : Fin (1+286*width (collect w).length) =>
    begin (collect w) 0 (26+↑i.val)

variable {v : Word} {n i j t r p : Nat} {b : Bool}

theorem retained (v : Word) : collect (input v)=v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    change collect ((!b)::b::input v)=b::v
    rw [collect,ih]

theorem installed (v : Word) (x : Int) : begin v 0 x=
    if selected v 0 x then true else if x=edge v.length then false else bare x := by
  rw [begin,show loadTime 0=0 by decide,run,start,inject,Copy.flip]
  by_cases a : selected v 0 x=true
  · rw [if_pos a,if_pos a]
    obtain ⟨i,_,rfl⟩ := (selection ..).mp a
    have g := margin i.isLt
    rw [if_neg (by unfold spot;omega),bare,same (j:=166) (by unfold spot slot;omega)]
    decide
  rw [if_neg a,if_neg a]
  split
  · subst x
    rw [bare,same (j:=64) (by unfold edge;omega)]
    decide
  rfl

theorem outside (v : Word) (x : Int) (l : x<26 ∨ edge v.length<x) : begin v 0 x=bare x := by
  have p : 26≤edge v.length := by unfold edge;omega
  rw [installed,if_neg _,if_neg (by omega)]
  rw [selection]
  rintro ⟨i,_,rfl⟩
  have g := margin i.isLt
  unfold spot slot at *
  omega

theorem encoded (v : Word) : code.row (input v)=begin v 0 := by
  funext x
  rw [Encoding.row]
  dsimp only [code,Spool.code]
  split
  · rename_i e
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,
      outside v x (.inl e),bare]
    exact same (by omega)
  simp only [retained]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show 26+↑(x-26).toNat=x by omega,retained]
  rename_i l
  rw [List.length_ofFn,retained] at l
  rw [outside v x (Or.inr (by unfold edge;omega))]
  simp only [retained,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,bare]
  exact same (by omega)

theorem ordinary (v : Word) : run (code.row (input v))=path v 0 := by
  rw [encoded]
  funext t
  rw [path,show loadTime 0=0 by decide,if_neg (by omega),Nat.sub_zero]

theorem literal (h : i<v.length) : code.row (input v) (slot v.length i)=v[i] := by
  have e := (at_write h (Nat.zero_le (2*v.length))).2
  rw [←ordinary,show loadTime 0=0 by decide,run,spot,Int.natCast_zero,Int.add_zero] at e
  exact e

theorem matched (h : 0<v.length) (l : allowed v j) :
    reader (run (code.row (input v))) v.length j=source v j := by
  rw [ordinary,physical (by omega) l,same_stream (by omega)]

theorem intrinsic (v : Word) :
    (∃ t,double (trace (code.row (input v)) 2) t) ↔
    Halts CTS.next CTS.halted (CTS.initial program (input v)) := by
  rw [halts]
  have e : trace (code.row (input v)) 2=signal v 0 := by
    funext t;rw [trace,ordinary];rfl
  rw [e]
  constructor
  · rintro ⟨t,u⟩ h
    exact (quiet h (Nat.zero_le _)).absent t u
  exact fun h => ⟨_,(sounded h 0).first.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel
