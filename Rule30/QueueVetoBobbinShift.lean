import Rule30.QueueVetoBobbinTiles

/-! Every selected high contributes a five-cell appendant, or
five zeros through five separate one-cell appends. The total
length is independent of the data despite the variable offset. -/
namespace Rule30.QueueVeto.Bobbin
open ForwardLoom.Bobbin (X Y copies zeros)
open ForwardLoom.Bobbin.Fifo (scan children phase sweep printed load)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Parity (total odd)
open Window (parity invert)
set_option maxRecDepth 8192

def strip : Bool → Nat → Word
  | _,0 => []
  | b,j+1 => test b++strip (!b) j

def mass (u : Word) := (children (scan 1 u).ones).length
def FirstPart (u : Word) (m : Nat) := (scan 1 u).write=1 ∧ mass u=m

theorem firstAppend {u : Word} {m : Nat} (h : FirstPart u m) (v : Word) :
    mass (u++v)=m+mass v := by
  rw [mass,ForwardLoom.Bobbin.Fifo.scan.append,ForwardLoom.Bobbin.Fifo.pre,h.1]
  rw [←h.2,mass,mass,children,children,children,List.flatMap_append,List.length_append]

theorem combine {u v : Word} {m n : Nat} (g : FirstPart u m) (h : FirstPart v n) :
    FirstPart (u++v) (m+n) := by
  refine ⟨?_,by rw [firstAppend g,h.2]⟩
  rw [ForwardLoom.Bobbin.Fifo.scan.append,g.1];exact h.1

theorem weigh (w : Word) : FirstPart (printed (bundle w)) (5*total w) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    rw [show bundle (b::w)=item b++bundle w from rfl,concatenate,total]
    have e : FirstPart (printed (item b)) (5*b.toNat) := by
      cases b <;> exact ⟨rfl,rfl⟩
    rw [show 5*(b.toNat+total w)=5*b.toNat+5*total w by omega]
    exact combine e ih

theorem weighed (b : Bool) (n : Nat) :
    FirstPart (printed (strip b n)) (5*n) ∧ (printed (strip b n)).length=20*n := by
  induction n generalizing b with
  | zero => exact ⟨⟨rfl,rfl⟩,rfl⟩
  | succ n ih =>
    rw [strip,concatenate,List.length_append,(ih _).2,
      show (printed (test b)).length=20 by cases b <;> rfl]
    have e : FirstPart (printed (test b)) 5 := by cases b <;> exact ⟨rfl,rfl⟩
    rw [show 5*(n+1)=5+5*n by omega]
    exact ⟨combine e (ih _).1,by omega⟩

theorem double (n : Nat) :
    strip false (2*n)=copies (firstHalf++secondHalf) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,strip,strip,Bool.not_false,Bool.not_true,
      ih,copies,List.append_assoc]
    rfl

theorem cut (b : Bool) (j m : Nat) :
    strip b (j+m)=strip b j++strip (b ^^ odd j) m := by
  induction j generalizing b with
  | zero => rw [Nat.zero_add];cases b <;> rfl
  | succ j ih =>
    rw [Nat.succ_add,strip,ih,strip,List.append_assoc]
    have g : (!b ^^ odd j)=(b ^^ odd (j+1)) := by
      have h : odd (j+1)=(!odd j) := by
        unfold odd;apply Bool.eq_iff_iff.mpr;simp;omega
      rw [h];cases b <;> cases odd j <;> rfl
    rw [g]

theorem split (w : Word) :
    tests w.length=strip false (total w)++
      strip (parity w) (2*w.length+1-total w+1) := by
  rw [tests,←double,show 2*(w.length+1)=total w+(2*w.length+1-total w+1) by
    have := Window.both w;omega,cut,Bool.false_xor];rfl

end Rule30.QueueVeto.Bobbin
