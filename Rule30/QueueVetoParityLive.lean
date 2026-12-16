import Rule30.QueueVetoParitySource

/-! At the generated pair, a one in phase zero writes a
persistent pair. A one in phase one writes one last zero. -/
namespace Rule30.QueueVeto.Parity
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)

def config (q : Bool) (v : Word) := if q then second v else first v
def result (s : Bool) : Word := if s then [true,false] else [false]

theorem phase (q : Bool) (v : Word) : (config q v).phase.val=q.toNat := by cases q <;> rfl

theorem tape (q : Bool) (v : Word) : (config q v).tape=v := by cases q <;> rfl

theorem erase (q : Bool) (v : Word) : CTS.next (config q (false::v))=config (!q) v := by
  cases q <;> simp [config,first,second,CTS.initial,Copper.Pad.target,program,CTS.next]

theorem clear (q : Bool) (n : Nat) (v : Word) :
    iterateSource CTS.next (config q (copies n++v)) n=config (q ^^ odd n) v := by
  induction n generalizing q with
  | zero => cases q <;> rfl
  | succ n ih =>
    have h : odd (n+1)= !odd n := by
      by_cases g : n%2=1 <;> simp [odd,g] <;> omega
    rw [show copies (n+1)=false::copies n from List.replicate_succ,
      List.cons_append,iterateSource,erase,ih,h]
    cases q <;> simp

theorem launch (q b : Bool) (v : Word) :
    iterateSource CTS.next (config q (token b++v)) 3=config (!q) (v++result (q ^^ b)) := by
  cases q <;> cases b <;>
    simp [config,first,second,CTS.initial,Copper.Pad.target,token,program,result,
      iterateSource,CTS.next,List.append_assoc]

variable (w : Word) (b : Bool)

theorem reached : current w b (cursor w)=config (odd (total w)) (rest w b) := by
  rw [cursor,current,state,plus]
  change iterateSource CTS.next (current w b (count w.length)) _=_
  rw [generated,produced]
  exact (clear false _ _).trans (by simp)

theorem small : cursor w+3+padding w=finish w.length := by
  have := filled w
  unfold cursor finish
  omega

theorem parity : odd (cursor w)=odd (total w) := by
  simp [odd,cursor,count];omega

theorem reset : ((!odd (total w)) ^^ odd (padding w))=false := by
  have := filled w
  unfold size at this
  have h : odd (padding w)= !odd (total w) := by
    by_cases g : total w%2=1 <;> simp [odd,g] <;> omega
  rw [h,Bool.xor_self]

theorem completed : current w b (finish w.length)=first (result (bit w b)) := by
  rw [←small,current,state,plus,plus]
  change iterateSource CTS.next (iterateSource CTS.next (current w b (cursor w)) _) _=_
  rw [reached,rest,launch,clear,reset]
  rfl

theorem drain (h : bit w b=false) : CTS.halted (current w b (finish w.length+1)) := by
  rw [current,successor,←current,completed,h]
  rfl

theorem regenerate (h : bit w b=true) (j : Nat) :
    current w b (finish w.length+2*j)=first [true,false] := by
  induction j with
  | zero => rw [Nat.mul_zero,Nat.add_zero,completed,h];rfl
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,current,state,plus]
    change iterateSource CTS.next (current w b (finish w.length+2*j)) _=_
    rw [ih]
    rfl

private theorem permanent {s : CTS.Config program} {i j : Nat} (l : i≤j)
    (h : CTS.halted (iterateSource CTS.next s i)) :
    CTS.halted (iterateSource CTS.next s j) := by
  rw [show j=i+(j-i) by omega,plus]
  generalize e : iterateSource CTS.next s i=v at *
  have u : CTS.next v=v := by
    cases v with
    | mk p w =>
      change w=[] at h
      rw [h]
      rfl
  induction (j-i) with
  | zero => exact h
  | succ t ih => rw [iterateSource,u];exact ih

theorem alive : live program (input w b) (finish w.length+1) := by
  intro i l h
  have z : CTS.halted (current w b (finish w.length)) := permanent (by omega) h
  rw [completed] at z
  cases a : bit w b <;> rw [a] at z <;> exact List.cons_ne_nil _ _ z

theorem productive (h : bit w b=true) (i : Nat) : ¬CTS.halted (current w b i) := by
  intro f
  have z : CTS.halted (current w b (finish w.length+2*i)) := permanent (by omega) f
  rw [regenerate w b h] at z
  exact List.cons_ne_nil _ _ z

theorem halting : Halts CTS.next CTS.halted (first (input w b)) ↔ bit w b=false := by
  cases h : bit w b
  · exact iff_of_true ⟨_,drain w b h⟩ rfl
  exact iff_of_false (fun ⟨i,f⟩ => productive w b h i f) (by decide)

end Rule30.QueueVeto.Parity
