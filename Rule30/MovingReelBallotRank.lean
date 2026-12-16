import Rule30.MovingReelBallotPatch

/-!
Load every candidate from the original false-half register. A digit
of the length and one literal cell determine each slot independently.
The layout does not locate the least set digit.
-/
namespace Rule30.MovingReel.Ballot
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare (lit)
open Gauge (heard)
open DoubleRelay.Bobbin.Weave (Machine)
open DoubleRelay.Bobbin.Track (machine down thin thin_at halve)

def address (r i : Nat) := 2^i*(2*r)
def sample (u : Word) (r i : Nat) := u[address r i]?.getD false
def candidate (u : Word) (r i : Nat) :=
  if u.length.testBit i then some (sample u r i) else none
def stream (u : Word) (r : Nat) := (List.range (u.length.log2+1)).map (candidate u r)
def startAt (u : Word) (r : Nat) := seed (stream u r)

variable {u v : Word} {h i r : Nat} {b : Bool}

theorem digits (e : u.length%2^(h+1)=2^h) (l : i≤h) :
    u.length.testBit i=decide (h=i) := by
  have a := congrArg (fun n : Nat=>n.testBit i) e
  dsimp only at a
  rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,Nat.testBit_two_pow] at a
  exact a

theorem enough (e : u.length%2^(h+1)=2^h) : h<u.length.log2+1 := by
  have w := Nat.mod_le u.length (2^(h+1))
  rw [e] at w
  have q := Nat.two_pow_pos h
  exact Nat.lt_succ_of_le ((Nat.le_log2 (by omega)).mpr w)

theorem lookup (l : i<u.length.log2+1) :
    (stream u r)[i]?=some (candidate u r i) := by
  rw [stream,List.getElem?_map,List.getElem?_range l];rfl

theorem rank (r : Nat) (e : u.length%2^(h+1)=2^h) :
    stream u r=List.replicate h none++some (sample u r h)::(stream u r).drop (h+1) := by
  have l : h<(stream u r).length := by simp only [stream,List.length_map,List.length_range];exact enough e
  have a := lookup (r:=r) (enough e)
  rw [candidate,digits e (Nat.le_refl _),if_pos (by simp),List.getElem?_eq_getElem l] at a
  have g : (stream u r).take h=List.replicate h none := by
    apply List.ext_getElem?
    intro i
    by_cases w : i<h
    · rw [List.getElem?_take,List.getElem?_replicate,if_pos w,if_pos w,
        lookup (Nat.lt_trans w (enough e)),candidate,digits e (by omega),if_neg (by simp;omega)]
    rw [List.getElem?_eq_none (by rw [List.length_take];omega),
      List.getElem?_eq_none (by rw [List.length_replicate];omega)]
  rw [←g,←Option.some.inj a,←List.drop_eq_getElem_cons l,List.take_append_drop]

theorem chosen (r : Nat) (e : u.length%2^(h+1)=2^h) :
    let z := startAt u r
    let x := run z (143*h)
    x 9=false ∧ run x 132 5=true ∧ run x 132 3=sample u r h ∧
      heard z (143*h+163) (sample u r h=false) := by
  dsimp only [startAt]
  rw [rank r e]
  have t := result h (sample u r h) ((stream u r).drop (h+1))
  exact ⟨t.1,t.2.1.1,t.2.1.2,t.2.2⟩

theorem sweep (P : Word) (e : u.length%2^(h+1)=2^h) :
    ∃v,(machine P).state (false,u) (h+1)=(true,v) ∧ ∀i,v[i]?=u[address i h]? := by
  have l : u.length=2^h*(2*(u.length/2^(h+1))+1) := by
    rw [Nat.mul_succ,←Nat.mul_assoc,←Nat.pow_succ,←e]
    exact (Nat.div_add_mod _ _).symm
  obtain ⟨v,g,d,f⟩ := down P u _ _ l
  refine ⟨thin v,?_,?_⟩
  · rw [Machine.state,g,halve,d,show (2*(u.length/2^(h+1))+1)%2=1 by omega];rfl
  intro i
  rw [thin_at,f,address]

theorem received {P : Word} (e : u.length%2^(h+1)=2^h)
    (t : (machine P).state (false,u) (h+1)=(true,v)) (q : v[r]?=some b) :
    u[address r h]?=some b ∧
    run (startAt u r) (143*h+132) 3=b ∧ heard (startAt u r) (143*h+163) (b=false) := by
  obtain ⟨v',f,g⟩ := sweep P e
  rw [t] at f
  have d : u[address r h]?=some b := by rw [←g,←(Prod.mk.inj f).2,q]
  have k : sample u r h=b := by rw [sample,d];rfl
  have z := chosen r e
  dsimp only at z
  rw [k] at z
  rw [run_add]
  exact ⟨d,z.2.2⟩

end Rule30.MovingReel.Ballot
