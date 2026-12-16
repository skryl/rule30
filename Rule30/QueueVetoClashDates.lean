import Rule30.QueueVetoClashHead

/-! There are three distinguishable timer histories per position.
All agreeing words of a given width have different launch dates,
even though the receiver uses a single common alignment. -/
namespace Rule30.QueueVeto.Clash
open Compare (Pairs same Board)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin (X Y)
open ForwardLoom.Bobbin.Fifo (State Digit Tape scan children send phase sweep printed load turn turns)
open ForwardLoom.Bobbin.Fifo.Clash (nums chunk tags)
open Rotor.Front.Pair.Compass.Queue.Binary (age body)
open Bobbin (program)
set_option maxRecDepth 8192
open Rotor.Front.Pair.Compass hiding after bit

def color (p : Bool × Bool) := if p.1==p.2 then some p.1 else none
def profile (ps : Pairs) := ps.map color
def signature (u : Word) : Option Bool :=
  if (u[8]?).getD false then some ((u[3]?).getD false) else none

theorem identify (p : Bool × Bool) (u : Word) :
    signature (children (rep (tailBlock p) 9)++u)=color p := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> rfl

theorem distinctBlock {p q : Bool × Bool} (g : color p=color q) :
    tailBlock p=tailBlock q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;> revert g <;> decide +kernel

theorem recover {ps qs : Pairs} (l : ps.length=qs.length)
    (h : children (last ps)=children (last qs)) : profile ps=profile qs := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp_all [profile]
  | cons p ps ih =>
    cases qs with
    | nil => simp at l
    | cons q qs =>
      rw [last,last,List.flatMap_cons,List.flatMap_cons,←last,←last,
        childrenAppend,childrenAppend] at h
      have e := congrArg signature h
      rw [identify,identify] at e
      rw [distinctBlock e] at h
      have g := ih (Nat.succ.inj l) (List.append_cancel_left h)
      rw [profile,profile,List.map_cons,List.map_cons,e]
      exact congrArg (color q::·) g

private theorem uniqueStart (n m : Nat) (u v : Word)
    (h : low n++true::u=low m++true::v) : n=m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => cases (List.cons.inj h).1
  | succ n ih =>
    cases m with
    | zero => cases (List.cons.inj h).1
    | succ m => exact congrArg Nat.succ (ih m (List.cons.inj h).2)

theorem counts {ps qs : Pairs} (e : tape ps=tape qs) : bad ps=bad qs := by
  have z (xs : Pairs) : tape xs=low (80*bad xs)++
      true::(pattern.tail++children (last xs)++children (remain xs)) := by
    simp only [tape,after,List.append_assoc]
    rfl
  rw [z,z] at e
  have := uniqueStart _ _ _ _ e
  omega

theorem histories {ps qs : Pairs} (h : ps.length=qs.length)
    (e : tape ps=tape qs) : profile ps=profile qs := by
  have d := counts e
  rw [tape,tape,after,after,remain,remain,d] at e
  exact recover h (List.append_cancel_left (List.append_cancel_right e))

def date (ps : Pairs) := Bobbin.rate*age (index ps.length) (tape ps)

theorem genuine (ps : Pairs) (k : Nat) :
    (board ps k).tick (input ps)=date ps := by
  change Bobbin.rate*age (index ps.length) (current ps (index ps.length)).tape=_
  rw [selected];rfl

theorem distinct {ps qs : Pairs} (l : ps.length=qs.length) (e : date ps=date qs) :
    profile ps=profile qs := by
  rw [date,date,age,age,l] at e
  have g := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.eq_of_mul_eq_mul_left Bobbin.speed e)
  exact histories l (Queue.Binary.injective (tape ps) (tape qs) (by omega))

theorem diagonal (u : Word) : profile (u.zip u)=u.map some := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change color (a,a)::profile (u.zip u)=some a::u.map some
    rw [ih,color];simp

theorem positives {u v : Word} (l : u.length=v.length) (e : date (u.zip u)=date (v.zip v)) :
    u=v := by
  have g := distinct (by simp [l]) e
  rw [diagonal,diagonal] at g
  have z := congrArg (List.map (fun x : Option Bool => x.getD false)) g
  simpa [List.map_map,Function.comp_def] using z

end Rule30.QueueVeto.Clash
