import Rule30.WatchHeadCanalSluiceResult

/-! A whole nonregular family can share the protected inlet.
Variable neutral frames delay the first pass without replacing
the later active writes on either decision. -/
namespace Rule30.SparseTag.Tide
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open Focus.Path (state)
open Depth (Walk)

def unit (x : Bool) : Bits := [x,false,true,false,false,false,false,false,
  false,false,false,false,false,false]
def pads (xs : Bits) := xs.flatMap unit
def raw (xs : Bits) (n : Nat) (b : Bool) := pads xs++Ratio.raw n b
def size (p n : Nat) := 14*p+Ratio.size n
def index (p n : Nat) := 14*p+Ratio.index n
def address (p n : Nat) := 3*index p n

def flags : Bits → Bits
  | x::_::true::_::_::_::_::_::_::_::_::_::_::_::w => x::flags w
  | _ => []
def depth (w : Bits) := Ratio.scale (w.length-14*(flags w).length)

variable (xs : Bits) (n : Nat) (b : Bool)

theorem width : (pads xs).length=14*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs h =>
    change (unit x++pads xs).length=_
    rw [List.length_append,h,show (unit x).length=14 from rfl,List.length_cons]
    omega

theorem length : (raw xs n b).length=size xs.length n := by
  rw [raw,List.length_append,width,Ratio.length];rfl

private theorem emptyPrefix (m k : Nat) : flags (Depth.raw (m+1) k false)=[] := by
  rw [Depth.raw,Depth.line,Depth.arm,show Depth.group (m+1)=[some true]++Depth.group m from rfl]
  rfl

theorem recover : flags (raw xs n b)=xs := by
  induction xs with
  | nil =>
    change flags (Ratio.raw n b)=[]
    cases b
    · change flags (Depth.raw (2*(n+1)) (2*(n+1)) false)=[]
      rw [show 2*(n+1)=2*n+1+1 by omega]
      exact emptyPrefix _ _
    change flags (Depth.raw (3*(n+1)) (n+1) false)=[]
    rw [show 3*(n+1)=3*n+2+1 by omega]
    exact emptyPrefix _ _
  | cons x xs h =>
    change flags ((unit x++pads xs)++Ratio.raw n b)=_
    rw [List.append_assoc]
    exact congrArg (x::·) h

theorem scale : depth (raw xs n b)=n := by
  rw [depth,length,recover,size,Nat.add_sub_cancel_left,Ratio.recovery]

theorem neutral : Sweep 0 (pads xs) 0 [] False := by
  induction xs with
  | nil => exact idle 0
  | cons x xs h =>
    have a : Sweep 0 (unit x) 0 [] False := by
      cases x <;> exact (pass 0 (unit _)).iff (by decide +kernel)
    exact (a.join h).iff (by simp)

theorem source : Reaches (CTS.initial program (raw xs n b)) ↔ b=true := by
  rw [raw,show CTS.initial _ _=atPhase 0 (pads xs++Ratio.raw n b) from rfl,
    (neutral xs).reach,List.append_nil,false_or]
  exact Ratio.source n b

theorem prelude :
    Walk (CTS.initial program (raw xs n b)) (14*xs.length)
      (CTS.initial program (Ratio.raw n b)) := by
  have c := Walk.sweep (neutral xs) (Ratio.raw n b)
  rw [width,List.append_nil] at c
  exact c

theorem walk :
    Walk (CTS.initial program (raw xs n true)) (index xs.length n) (atPhase 3 (Ratio.payload n)) :=
  (prelude xs n true).compose (Ratio.walk n)

theorem generated : state program (raw xs n true) (index xs.length n)=
    atPhase 3 (Ratio.payload n) := (walk xs n).1

theorem path : Couple.Path target (raw xs n true) (index xs.length n) :=
  fun j l => ⟨(walk xs n).live (by simp [atPhase,Ratio.payload]) j l,(walk xs n).2 j l⟩

theorem marked : Mark (state program (raw xs n true) (index xs.length n)) := by
  rw [generated]
  exact ⟨rfl,rfl⟩

theorem sustained (i : Nat) :
    ¬CTS.halted (state program (raw xs n false) i) ∧
    ¬Mark (state program (raw xs n false) i) := by
  refine ⟨?_,fun h => Bool.false_ne_true ((source xs n false).mp ⟨i,h⟩)⟩
  by_cases h : i<14*xs.length
  · exact (prelude xs n false).live (by
      change Ratio.raw n false≠[]
      intro e
      have b := Ratio.length n false
      rw [e,List.length_nil,Ratio.size] at b
      omega) i h
  rw [state,show i=14*xs.length+(i-14*xs.length) by omega,Focus.Path.plus]
  change ¬CTS.halted (At (At (CTS.initial program (raw xs n false)) (14*xs.length)) _)
  rw [(prelude xs n false).1]
  exact Depth.perpetual (2*(n+1)) _

theorem nonregular {L : Bits → Prop} (d : Nat) (hd : 0<d)
    (h : ∀n,d∣n+1 → ∀b,L (raw xs n b) ↔ b=true) : ¬regular L := by
  rintro ⟨S,u,z,f,g,e⟩
  apply Ratio.nonregular (L:=fun w => L (pads xs++w)) d hd h
  exact ⟨S,u,(pads xs).foldl f z,f,g,fun w => by rw [←List.foldl_append];exact e _⟩

end Rule30.SparseTag.Tide
