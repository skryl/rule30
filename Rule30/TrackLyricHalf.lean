import Rule30.TrackLyricMagnitude
import Rule30.DoubleRelayBobbinTrackLatchFixed

/-! The common first half survives the exact Fixed framing. At the
midpoint the two possible cell records both begin later than the
usual cell. The entire initial word has a simple exact length. -/
namespace Rule30.TrackLyric.Half
open DoubleRelay.Bobbin
open Track (Alphabet Controller Sym mark)
open Track.Latch
open Weave.Counter (fresh origin width compact level)
open Weave.Counter.Small (Letter shrink)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1600

section Framing
variable {α : Type} (a : Alphabet α) (c : Controller α)

def stride := (bank a c).length+16*(enlarge a).B
def front (w : List α) := panel a c [] ++ body a c (mark true w)

theorem front_join (w v : List α) (l : 0<w.length) :
    input a c (w++v)=front a c w ++ body a c (v.map (Sym.cell false) ++ [.last]) := by
  cases w with
  | nil => contradiction
  | cons b w =>
    simp [input,Track.Latch.framed,front,mark,body,Alphabet.tape,List.map_append,
      List.flatMap_append,List.append_assoc]

private theorem amountAt (x : α) (b : Bool) (h : c.kind x=.localStep) :
    ((enlarge a).block c (bank a c) (.cell b x)).length=stride a c := by
  rw [Alphabet.block_length,Track.width,h]
  exact congrArg ((bank a c).length+·) (Nat.add_zero _)

private theorem tailSize (w : List α) (h : ∀x∈w,c.kind x=.localStep) :
    (body a c (w.map (Sym.cell false))).length=w.length*stride a c := by
  induction w with
  | nil => simp [body,Alphabet.tape]
  | cons x w ih =>
    simp only [body,List.map_cons,Alphabet.tape_cons,List.length_append,List.length_cons,Nat.succ_mul]
    rw [amountAt a c x false (h _ List.mem_cons_self),
      show ((enlarge a).tape c (bank a c) (w.map (Sym.cell false))).length=w.length*stride a c from
        ih (fun y h' => h y (List.mem_cons_of_mem _ h')),Nat.add_comm]

theorem header (w : List α) (h : ∀x∈w,c.kind x=.localStep) :
    (front a c w).length=(w.length+1)*stride a c := by
  have b : (panel a c []).length=stride a c := by
    simp [panel,Track.Latch.rim,Track.Latch.head_length_bank,stride]
  rw [front,List.length_append,b,Nat.succ_mul,Nat.add_comm]
  congr 1
  cases w with
  | nil => simp [mark,body,Alphabet.tape]
  | cons x w =>
    rw [mark,body,Alphabet.tape_cons,List.length_append,amountAt a c x true (h _ List.mem_cons_self),
      show ((enlarge a).tape c (bank a c) (w.map (Sym.cell false))).length=w.length*stride a c from
        tailSize a c w (fun y h' => h y (List.mem_cons_of_mem _ h')),
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem full (w : List α) (h : ∀x∈w,c.kind x=.localStep) :
    (input a c w).length=(w.length+2)*stride a c+2*(enlarge a).B := by
  have e : input a c w=front a c w++[(Sym.last : Sym α)].flatMap ((enlarge a).block c (bank a c)) := by
    simp [input,Track.Latch.framed,front,body,Alphabet.tape,List.flatMap_append,List.append_assoc]
  rw [e,List.length_append,header a c w h,List.flatMap_singleton,Alphabet.block_length,Track.width,
    show (w.length+2)*stride a c=(w.length+1)*stride a c+stride a c from Nat.succ_mul _ _]
  unfold stride
  omega

end Framing

abbrev Raw := Weave.Counter.Cell (Fin Universal.size)
abbrev Symbol := Letter (Fin Universal.size)
def base := stride Fixed.alphabet Fixed.controller

def initial (n : Nat) := (Weave.Index.array n plain).map shrink
def stem (n : Nat) := front Fixed.alphabet Fixed.controller (initial n)
def tape (p : Two.CM.Table) (x y : Nat) :=
  Fixed.word (Two.CM.program p) (Two.CM.start p ⟨0,x,y⟩)

private theorem firstKind {Q : Type} (p : Weave.Counter.Program Q) (q : Q)
    (x y b d : Bool) :
    (Weave.Counter.Small.machine p).kind (shrink (fresh q x y b d))=
      (if Weave.Counter.stopping p q then Track.Kind.halt else .localStep) := rfl

theorem running (x y b d : Bool) :
    Fixed.controller.kind (shrink (fresh Universal.entry x y b d))=.localStep := by
  have h : Universal.program Universal.entry≠.halt :=
    Universal.active (fun _ : Fin 1 => .halt) ⟨0,0,0⟩
  rw [Fixed.controller,firstKind,Weave.Counter.stopping]
  cases e : Universal.program Universal.entry <;> first | rfl | contradiction

private theorem arrayRuns {n : Nat} {f : Nat → Raw}
    (ok : ∀i,Fixed.controller.kind (shrink (f i))=.localStep) :
    ∀x∈(Weave.Index.array n f).map shrink,Fixed.controller.kind x=.localStep := by
  intro x h
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact ok i

theorem span (n : Nat) : (stem n).length=(n+1)*base := by
  have h : (initial n).length=n := by rw [initial,List.length_map,Weave.Index.array_length]
  rw [stem,header _ _ _ (show ∀x∈initial n,Fixed.controller.kind x=.localStep from
    arrayRuns (f:=plain) (fun _ => running _ _ _ _)),h]
  rfl

variable (p : Two.CM.Table) (x y : Nat)

def point (i : Nat) := origin (start p x y) (rank p x y) i

theorem layout :
    tape p x y=input Fixed.alphabet Fixed.controller
      ((Weave.Index.array (width (rank p x y)) (point p x y)).map shrink) := by
  have l : level (start p x y)=rank p x y := by
    rw [level,show (start p x y).y=0 from rfl,Nat.max_zero];rfl
  change input _ _ ((compact (start p x y)).map shrink)=_
  rw [compact,l]
  rfl

theorem size :
    (tape p x y).length=2*(stem (2^rank p x y)).length+2*(enlarge Fixed.alphabet).B := by
  have h (i : Nat) : Fixed.controller.kind (shrink (point p x y i))=.localStep := running _ _ _ _
  rw [layout,full _ _ _ (arrayRuns h),List.length_map,Weave.Index.array_length,span,
    width,Nat.pow_succ,show 2^rank p x y*2+2=2*(2^rank p x y+1) by omega,Nat.mul_assoc]
  rfl

theorem block (i : Nat) (a : 0<i) (l : i≤2^rank p x y) :
    ∃z,tape p x y=stem i++(enlarge Fixed.alphabet).block Fixed.controller
      (bank Fixed.alphabet Fixed.controller) (.cell false (shrink (point p x y i)))++z := by
  have startEq : Weave.Index.array i (point p x y)=Weave.Index.array i plain :=
    Weave.Index.array_ext _ _ _ (fun j b => cell p x y j (by omega))
  have pre : Weave.Index.array (i+1) (point p x y) <+:
      Weave.Index.array (width (rank p x y)) (point p x y) :=
    arrayPrefix (by rw [width,Nat.pow_succ];omega) (fun _ _ => rfl)
  obtain ⟨v,e⟩ := pre
  rw [Weave.Index.array_succ,startEq] at e
  rw [layout,←e,List.append_assoc,List.map_append,List.cons_append,List.map_cons,front_join _ _ _ _
      (by rw [List.length_map,Weave.Index.array_length];omega),List.map_cons,List.cons_append,
      body,Alphabet.tape_cons,←List.append_assoc]
  exact ⟨_,rfl⟩

theorem shared (n : Nat) (a : 0<n) (l : n≤2^rank p x y) : stem n <+: tape p x y := by
  obtain ⟨z,h⟩ := block p x y n a l
  rw [h]
  exact (List.prefix_append _ _).trans (List.prefix_append _ _)

end Rule30.TrackLyric.Half
