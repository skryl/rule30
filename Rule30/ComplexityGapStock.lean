import Rule30.ComplexityGapBoard
import Rule30.ComplexityGapWord
import Rule30.BobbinLogicTailPrimeEpochForkTail

/-! The period-36 western stock generates the exact boundary required
by an endless sequence of hold packets. Only the finite command prefix
needs to be prepared by inverse carrier steps. -/
namespace Rule30.Complexity.Gap
open Carrier
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile
set_option Elab.async false
set_option maxHeartbeats 3100000

def prepare (qs : List Commands.Op) (y : Row) := qs.foldr Commands.undo y

theorem drop {x y : Row} (qs rs : List Commands.Op)
    (h : Agree 0 x (prepare (qs++rs) y)) :
    Agree 0 (ray x qs.length) (prepare rs y) := by
  induction qs generalizing x with
  | nil => rw [List.length_nil,Transit.Wake.start];exact h
  | cons q qs ih =>
    rw [List.cons_append,prepare,List.foldr_cons] at h
    rw [List.length_cons,Nat.add_comm,add]
    apply ih
    intro j l
    exact (h.after 1 j l).trans (Commands.advance_undo q _ j l)

def size (w : List Bool) := 6*w.length
def host (w : List Bool) (u : Bool) (east : Row) : Row := fun i =>
  if i≤0 then prepare (tape (train w) (size w)) (ray EpochFork.stock (size w)) i
  else if i≤9 then view (train w) 0 u (i.toNat+1) else east i

variable (w : List Bool) (u : Bool) (east : Row)

theorem release : Agree 0 (ray (host w u east) (size w)) (ray EpochFork.stock (size w)) := by
  have h := drop (x:=host w u east) (y:=ray EpochFork.stock (size w))
    (tape (train w) (size w)) [] (by rw [List.append_nil];exact fun _ g => if_pos g)
  rw [length] at h
  exact h

theorem patch :
    (∀k : Nat,216*w.length≤k → host w u east (-↑k)=EpochFork.stock (-↑k)) ∧
      ∀i,9<i → host w u east i=east i := by
  have h : EpochFork.Tail (ray (host w u east) (size w)) 0 (0+size w) := by
    rw [Nat.zero_add]
    exact fun k _ => release w u east _ (by omega)
  have b := EpochFork.recover (size w) h
  constructor
  · intro k l
    exact (b k (by unfold size;omega)).trans (congrFun (Transit.Wake.start _) _)
  intro i l
  rw [host,if_neg (by omega),if_neg (by omega)]

private theorem tailControl (t : Nat) :
    ray EpochFork.stock t (-1)=control ((t+1)%3==0) ((t+2)%3==0)
      ((t+3)%3==0) ((t+4)%3==0) := by
  have tab (j : Fin 3) :
      (EpochFork.phase j).testBit 35=control ((j.val+1)%3==0) ((j.val+2)%3==0)
        ((j.val+3)%3==0) ((j.val+4)%3==0) := by decide +revert +kernel
  have a := tab (EpochFork.pos t)
  have e (i : Nat) : ((EpochFork.pos t).val+i)%3=(t+i)%3 := by
    unfold EpochFork.pos
    simp only
    omega
  rw [e,e,e,e] at a
  rw [EpochFork.run,EpochFork.wind]
  exact a

theorem boundary (t : Nat) : Guard (host w u east) (train w) t := by
  by_cases b : t<size w
  · let rest := (List.range (size w-(t+1))).map (fun i => wire (train w) (t+1+i))
    have q : tape (train w) (size w)=tape (train w) t ++ wire (train w) t :: rest := by
      conv => lhs;rw [show size w=t+1+(size w-(t+1)) by omega]
      simp [tape,rest,List.range_add,List.range_succ,Function.comp_def]
    have h : Agree 0 (host w u east) (prepare (tape (train w) (size w))
        (ray EpochFork.stock (size w))) := fun _ g => if_pos g
    rw [q] at h
    have a := drop _ _ h
    rw [length,prepare,List.foldr_cons] at a
    have k := Commands.prepared (wire (train w) t)
      (prepare rest (ray EpochFork.stock (size w))) 0
    rw [Commands.back,Commands.pair] at k
    rw [Guard,a _ (by decide),a _ (by decide)]
    exact ⟨congrArg Prod.fst k,congrArg Prod.snd k⟩
  have a := (release w u east).after (t-size w)
  rw [←add,←add,Nat.add_sub_of_le (by omega)] at a
  unfold size at b
  rw [Guard,a _ (by decide),a _ (by decide),EpochFork.low,tailControl,
      idle w (t+1) (by omega),idle w (t+2) (by omega),
      idle w (t+3) (by omega),idle w (t+4) (by omega)]
  exact ⟨rfl,rfl⟩

theorem installed : Section (host w u east) (train w) 0 u := by
  intro i b
  have g := boundary w u east 0
  match i with
  | 0 => exact g.1
  | 1 => exact g.2
  | i+2 =>
    change host w u east _=_
    rw [host,if_neg (by omega),if_pos (by omega)]
    congr 1
    omega

theorem allTime (t : Nat) :
    let x := host w u east
    ray x t 4=train w t ∧ ray x t 6=train w t ∧ ray x t 7=train w t ∧ ray x t 8=false ∧
      ray x t 9=total (train w) u t ∧ ray x (t+1) 9=(total (train w) u t ^^ train w t) :=
  read (installed w u east) (legal w) (fun i _ => boundary w u east i)

theorem execute (k : Nat) :
    let x := host w u east
    ray x (6*k) 9=parity w u k ∧ ray x (6*k+2) 7=digit w k ∧
      ray x (6*k+3) 7= !digit w k ∧ ray x (6*(k+1)) 9=(parity w u k ^^ digit w k) := by
  have a (t : Nat) := (allTime w u east t).2.2.1
  have b (t : Nat) := (allTime w u east t).2.2.2.2.1
  exact ⟨(b _).trans (count _ _ _),(a _).trans (issued w k).1,(a _).trans (issued w k).2,
    (b _).trans ((count _ _ _).trans (step _ _ _))⟩

theorem keep (k : Nat) :
    ray (host w u east) (size w+6*k) 9=w.foldl (· ^^ ·) u := by
  rw [size,←Nat.mul_add,(execute w u east _).1,parity,List.take_of_length_le (by omega)]

end Rule30.Complexity.Gap
