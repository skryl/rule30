import Rule30.PentaTollEastStrikeGridFifoSerialOverlap
import Rule30.PentaTollEastStrikeGridFifoSerialUniversal

/-! Every actual Fixed input contains the same long terminal spacer.
Its paired-bit code uses the nonreturning 16-periodic pattern. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Front
open DoubleRelay.Bobbin
open scoped List
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 720

def gap (n : Nat) := Weave.input (Track.Z n)
def cells (n : Nat) := Frame.letters (gap n)

theorem sizeGap (n : Nat) : (gap n).length=8*n := by
  rw [gap,Weave.length,Track.Z_length]

theorem sizeCells (n : Nat) : (cells n).length=16*n := by
  rw [cells,Frame.sizeLetters,sizeGap]
  omega

theorem cons (n : Nat) : cells (n+1)=cells 1++cells n := by
  rw [cells,cells,cells,gap,gap,gap,Nat.add_comm,Track.Z_add,Weave.input,List.flatMap_append,
    Frame.add,Weave.input,Weave.input]

theorem sample (n i : Nat) (l : i<(cells n).length) :
    (cells n)[i]=Ring.initial i := by
  induction n generalizing i with
  | zero => rw [sizeCells] at l;omega
  | succ n ih =>
    have a : ∀k : Fin 16,(cells 1)[k.val]?.getD false=Ring.initial k.val := by decide +kernel
    generalize e : cells (n+1)=v at *
    rw [cons] at e
    subst v
    by_cases b : i<(cells 1).length
    · rw [List.getElem_append_left b]
      have q := a ⟨i,by rw [sizeCells] at b;omega⟩
      rw [List.getElem?_eq_getElem b] at q
      exact q
    rw [List.getElem_append_right (by omega),ih]
    rw [sizeCells,Ring.initial,Ring.plane,Ring.plane,show (↑(i-16*1:Nat):Int)%16=i%16 by
      rw [sizeCells] at b;omega]

theorem strip {x : Row} {a : Int} {n : Nat} (e : Window.Slice x a (cells n)) :
    Ring.Strip x a (16*n) := by
  intro j l u
  have d : (j-a).toNat<(cells n).length := by rw [sizeCells];omega
  have h := e _ d
  rw [sample n _ d,show (↑(j-a).toNat:Int)=j-a by omega,show a+(j-a)=j by omega] at h
  exact h

theorem middle {x : Row} {a : Int} {w v u : Word} (e : Window.Slice x a (w++v++u)) :
    Window.Slice x (a+w.length) v := by
  intro i l
  have h := e (w.length+i) (by rw [List.length_append,List.length_append];omega)
  rw [List.getElem_append_left (by rw [List.length_append];omega),
    List.getElem_append_right (by omega),
    show a+↑(w.length+i:Nat)=a+w.length+i by omega] at h
  simpa only [Nat.add_sub_cancel_left] using h

theorem inside {x : Row} (q n : Nat) (w v h : Word)
    (e : Window.Slice x 0 (Frame.text 56 q (w++gap n++v) h)) :
    Ring.Strip x (64+2*(w.length:Int)) (16*n) := by
  rw [Frame.text,Frame.body,Frame.add,Frame.add,←List.append_assoc,←List.append_assoc,
    ←List.append_assoc] at e
  have u := middle (v:=cells n) (w:=Frame.header 56 q (w++gap n++v).head?++Frame.letters w)
      (u:=Frame.letters v++false::h) (by rw [←List.append_assoc];exact e : Window.Slice x 0 _)
  rw [List.length_append,Frame.sizeHeader,Frame.sizeLetters,
    show (0:Int)+↑(8+56+2*w.length:Nat)=64+2*(w.length:Int) by omega] at u
  exact strip u

theorem base : (Weave.Counter.Small.symbols Universal.size).B=2097152 := by
  rw [Track.Alphabet.B,Track.Alphabet.h,(Weave.Counter.Small.full _).1,Universal.size_eq]
  have a : 19≤(3*(312*719)+2).log2 := (Nat.le_log2 (by decide)).mpr (by decide)
  have b : (3*(312*719)+2).log2<20 := (Nat.log2_lt (by decide)).mpr (by decide)
  rw [show Nat.log2 (3*(312*719)+2)=19 by omega]

theorem tail {α : Type} (a : Track.Alphabet α) (c : Track.Controller α) (w : List α)
    (n : Nat) (l : n≤18*a.B-2) : Track.Z n <:+ a.input c w := by
  have g : Track.Z n <:+ a.block c (a.program c) .last := Track.frame_right _ l
  rw [Track.Alphabet.input,Track.Alphabet.raw,Track.Alphabet.tape,List.flatMap_append,
    List.flatMap_singleton]
  exact g.trans (List.suffix_append _ _)

theorem suffix {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)) :
    ∃w,Track.Fixed.input p s=w++gap 37748734 := by
  have a (x : Nat) : ∃w,Track.Fixed.tape x=w++gap 37748734 := by
    have u : Track.Z 37748734 <:+ Track.Binary.word Universal.program (Track.Fixed.start x) :=
      tail _ _ _ _ (by rw [base];decide)
    obtain ⟨v,l⟩ := u
    refine ⟨Weave.input v,?_⟩
    rw [Track.Fixed.tape,Track.Binary.input,←l,Weave.input,List.flatMap_append]
    rfl
  exact a _

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Front
