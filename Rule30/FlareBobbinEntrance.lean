import Rule30.FlareBobbinTaps

/-! A 30-cell prefix builds an eastern Flare entrance at tick 29 with arbitrary data above it. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin

open Fast (Clock Top)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (Digit Tape pop put scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {c : Clock} {s y : Memory} {k i j t n : Nat}

open Center.Reverse (word crop short)
open Center.Masks (word_next)
open Center (word_bit)
open Port (Rest)
open Resend.Rise (grow)
variable {x : Row} {a : Int}

def launchKey := 0x3ad99e78
def west (i : Nat) : Int := 47+39*↑i

def clean : List Nat → List Nat
  | [] => []
  | y::ys => if y ∈ ys then clean ys else y::clean ys

private theorem remains {y : Nat} {w : List Nat} (h : y∈w) : y∈clean w := by
  induction w with
  | nil => contradiction
  | cons z zs ih =>
    rw [List.mem_cons] at h
    rw [clean]
    split
    · rename_i g
      exact ih (h.elim (fun a => by rwa [a]) id)
    rw [List.mem_cons]
    exact h.imp_right ih

def choices : Nat → List Nat
  | 0 => [launchKey]
  | i+1 =>
      clean ((choices i).flatMap fun y =>
        [pass 30 (west i) false y,pass 30 (west i) false (y+2^30)])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem edges : ∀ i : Fin 29,
    (choices i.val).all (fun y => y.testBit 0==bit (west i.val))=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem finish :
    (choices 29).all (fun y => y%2^22==0xf0737)=true := by decide +kernel

def Socket (x : Row) (a : Int) := Base x a 47 ∧ Center.Reverse.word x a 30=launchKey

theorem Socket.rest (h : Socket x a) : Rest x a := by
  exact ⟨h.1,by rw [←Port.shrink _ _ 30 9 (by decide),h.2];rfl⟩

theorem Socket.path (h : Socket x a) (l : i≤29) :
    Base (run x i) a (west i) ∧ Center.Reverse.word (run x i) a 30 ∈ choices i := by
  induction i with
  | zero => exact ⟨h.1,by rw [choices,run,h.2];simp⟩
  | succ i ih =>
    obtain ⟨e,q⟩ := ih (by omega)
    have u := List.all_eq_true.mp (edges ⟨i,by omega⟩) _ q
    dsimp only at u
    rw [beq_iff_eq,word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero] at u
    constructor
    · have z := e.next (d:=false) (.inr (.inr u))
      rw [back,if_neg (by decide),Int.sub_zero,Int.sub_zero,
        show west i+39=west (i+1) by unfold west;omega] at z
      exact z
    have d : run x i (a-1)=bit (west i-1) := by
      rw [e _ (by omega),show west i+(a-1-a)=west i-1 by omega]
    have v := word_next (run x i) (a-1) 30
    rw [Int.sub_add_cancel,d] at v
    rw [run,v,choices]
    apply remains
    rw [List.mem_flatMap]
    refine ⟨_,q,?_⟩
    have b := short (run x i) a 31
    have f := crop (run x i) a 30
    rw [show 30+1=31 by rfl] at f
    change pass 30 (west i) false (Center.Reverse.word (run x i) a 31) ∈ _
    rcases show Center.Reverse.word (run x i) a 31=Center.Reverse.word (run x i) a 30 ∨
        Center.Reverse.word (run x i) a 31=Center.Reverse.word (run x i) a 30+2^30 by omega with g|g <;>
      rw [g] <;> simp

theorem Socket.quiet (h : Socket x (site n)) (l : i≤29) : ¬lit (run x i) :=
  (h.path l).1.quiet (by unfold site;omega) (by unfold site west;omega)

theorem Socket.build (h : Socket x (site n)) :
    Rest (run x 29) (site (n+1)) := by
  obtain ⟨v,q⟩ := h.path (i:=29) (by decide)
  have g := List.all_eq_true.mp finish _ q
  rw [beq_iff_eq,Port.shrink _ _ _ 22 (by decide)] at g
  have u : Center.Reverse.word (run x 29) (site n) 13=0x737 := by
    rw [←Port.shrink _ _ 22 13 (by decide),g]
  refine ⟨grow v u (by unfold site;omega) (by decide) (by decide +kernel),?_⟩
  have w : Center.Reverse.word (run x 29) (site n) 22/2/2/2/2/2/2/2/2/2/2/2/2/2=120 := by rw [g]
  simp only [Center.Reverse.tail] at w
  rw [show site n+1+1+1+1+1+1+1+1+1+1+1+1+1=site (n+1) by unfold site;omega] at w
  exact w

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin
