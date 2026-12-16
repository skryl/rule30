import Rule30.CouplerTrailLabel

/-! Ten explicit earlier writes per tile, each at its own moving
tap on the same orbit and strictly before the comparison sample. -/
namespace Rule30.Coupler.Corridor.Trail
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 160000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)
open ForwardLoom.Bobbin (blank offset tip)
open ForwardLoom.Bobbin.Fifo (scan children sweep birth printedAt)
open HiddenTile.Ivy.Fifo (table tick)
local notation "cursor" => ForwardLoom.Bobbin.Fifo.phase

open Bobbin (finish probe sample schedule third)

def slot (c : Bool) (j : Fin 10) := (if c then 7 else 2)+5*j.val
def tickAt (w : Word) (i : Fin w.length) (j : Fin 10) :=
  200*w.length+61+(60*i.val+slot w[i] j)
def readAt (w : Word) (a b : Bool) (i : Nat) := q.P*stamp (records w a b) i
def cell (w : Word) (a b : Bool) (r i : Nat) :=
  run (row w a b r) (readAt w a b i) (center w a b r+Bobbin.probe i+↑(readAt w a b i))

variable (w : Word) (a b : Bool) (r : Nat)

theorem each (c : Bool) (j : Fin 10) :
    slot c j<60 ∧ (printed (tile c))[slot c j]?=some true := by
  decide +kernel +revert

theorem atSlot (i : Fin w.length) (j : Fin 10) :
    (printed (lead w))[60*i.val+slot w[i] j]?=some true := by
  induction w with
  | nil => exact False.elim (by have := i.isLt;simp at this)
  | cons c w ih =>
    rw [lead,List.flatMap_cons,←lead,printed,List.flatMap_append,←printed,←printed]
    cases i with
    | mk k l =>
      cases k with
      | zero =>
        change (_++_)[0+slot c j]?=_
        rw [Nat.zero_add,List.getElem?_append_left
          (by rw [(tileShape c).2.1];exact (each c j).1)]
        exact (each c j).2
      | succ k =>
        have h : k<w.length := Nat.lt_of_succ_lt_succ l
        let u : Fin w.length := ⟨k,h⟩
        change (_++_)[60*(k+1)+slot w[u] j]?=_
        rw [List.getElem?_append_right (by rw [(tileShape c).2.1];omega),
          (tileShape c).2.1,show 60*(k+1)+slot w[u] j-60=60*k+slot w[u] j by omega]
        exact ih u

theorem lineSize : (records w a b).length=20*w.length+6 := by
  rw [records,List.length_append,width];rfl

theorem reached : date w.length<third (records w a b) := by
  have u := (lookup a b).1
  rw [Bobbin.third,Bobbin.finish,lineSize,records,printed,List.flatMap_append,
    List.length_append,←printed,←printed,field,←old,date]
  omega

theorem shared (i : Nat) (l : i≤date w.length) :
    cell w a b r i=sample (records w a b) i := by
  have y : q.tap (rankAt w.length+1)≤Bobbin.probe i := by
    rcases Nat.lt_or_eq_of_le l with t|rfl
    · exact Int.le_of_lt (q.decreasing (by unfold rankAt;omega : 3*i+1<rankAt w.length+1))
    exact Int.le_refl _
  have z : q.tap (Bobbin.limitRank (records w a b).length)≤Bobbin.probe i :=
    Int.le_of_lt (q.decreasing (by
      rw [lineSize,Bobbin.limitRank]
      unfold date at l
      omega : 3*i+1<Bobbin.limitRank (records w a b).length))
  rw [cell,readAt,sample,retained _ _ _ _ _ _ y,Bobbin.retained _ _ _ z];rfl

theorem ordered (i : Nat) (h : i≤date w.length) :
    moment (records w a b) i≤moment (records w a b) (date w.length) := by
  let u := records w a b
  have g (m : Nat) (l : i+m≤date w.length) : moment u i≤moment u (i+m) := by
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih =>
      have z := reached w a b
      obtain ⟨e,s,_⟩ := schedule u (i+m) (by unfold u;omega)
      exact Nat.le_trans (ih (by omega)) (Nat.le_trans (Nat.le_of_lt e) s)
  simpa only [Nat.add_sub_of_le h] using g (date w.length-i) (by omega)

theorem writes (i : Fin w.length) (j : Fin 10) :
    let k := tickAt w i j
    cell w a b r k=true ∧
    atStep w a b (k+1)=(atStep w a b k).tail++[false] ∧
    readAt w a b k<moment (records w a b) (k+1) ∧
    moment (records w a b) (k+1)<visit w a b 0 := by
  let u := records w a b
  let k := tickAt w i j
  let l := 60*i.val+slot w[i] j
  have d : l<(printed (lead w)).length := by
    have p := (each w[i] j).1
    rw [field]
    unfold l
    omega
  have v : (printed u)[l]?=some true := by
    rw [show printed u=printed (lead w)++printed (tail a b) from List.flatMap_append ..,
      List.getElem?_append_left d]
    exact atSlot w i j
  have o : l<(printed u).length := by
    rw [show printed u=printed (lead w)++printed (tail a b) from List.flatMap_append ..,
      List.length_append];omega
  have e : finish u.length+l=k := by
    unfold u
    rw [lineSize]
    unfold finish l k tickAt
    omega
  have y : k<date w.length := by
    rw [field] at d
    unfold date k tickAt
    unfold l at d
    omega
  have p : production source (3*k) true=[false] := by
    have c : Queue.phase source (3*k)=⟨3,by decide⟩ := by
      apply Fin.ext
      change (3*k)/3%5=3
      unfold k tickAt slot
      split <;> omega
    rw [production,c];rfl
  have z := Bobbin.written u l o
  dsimp only at z
  rw [e,v,Option.getD_some,p] at z
  have t := schedule u k (by have := reached w a b;unfold u;omega)
  exact ⟨(shared w a b r k (by omega)).trans z.1,z.2.1,t.2.2 z.1,
    Nat.lt_of_le_of_lt (ordered w a b (k+1) y) (firstSample w a b).1⟩

theorem unique (i m : Fin w.length) (j k : Fin 10)
    (h : tickAt w i j=tickAt w m k) : i=m ∧ j=k := by
  have x := (each w[i] j).1
  have y := (each w[m] k).1
  unfold tickAt at h
  have q : i=m := Fin.ext (by omega)
  subst m
  refine ⟨rfl,Fin.ext ?_⟩
  unfold slot at h
  omega

end Rule30.Coupler.Corridor.Trail
