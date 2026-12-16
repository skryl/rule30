import Rule30.TrackLyricHalf
import Rule30.DoubleRelayBobbinTrackLatchEdgeCore

/-! The first changed array record can be read from one actual letter
position in each frame. Its zero padding displaces the leading high of
the bank by 624 or 780 cells. -/
namespace Rule30.TrackLyric.Half
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (Alphabet Sym frame Z)
open Track.Latch
open Weave.Counter (fresh origin)
open Weave.Counter.Small (shrink)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1800

theorem padding {P : Word} (b : P[0]?=some true) (z n d : Nat) (h : d≤z) (t : Word) :
    (frame P z n++t)[d]?=some (decide (d=z)) := by
  rw [frame,List.append_assoc,List.append_assoc]
  by_cases e : d=z
  · subst d
    have p : 0<P.length := by cases P <;> first | contradiction | simp
    rw [List.getElem?_append_right (by rw [Track.Z_length];omega),Track.Z_length,Nat.sub_self,
      List.getElem?_append_left p,b,decide_eq_true rfl]
  rw [List.getElem?_append_left (by rw [Track.Z_length];omega)]
  simp [Z,List.getElem?_replicate,e,show d<z by omega]

private theorem place (q : Fin Universal.size) (b m : Bool) :
    (enlarge Fixed.alphabet).place (.cell false (shrink (fresh q b false false m)))=
      4+3*(312*q.val+104*(if m then 2 else 0)+52*b.toNat) := by
  cases b <;> cases m <;> rfl

variable (p : Two.CM.Table) (x y : Nat)

theorem shift (i : Nat) (a : 0<i) (l : i≤2^rank p x y) :
    let z := (enlarge Fixed.alphabet).place (.cell false (shrink (point p x y i)))
    (i<2^rank p x y ∧ z=2812) ∨ (i=2^rank p x y ∧ (z=3436 ∨ z=3592)) := by
  dsimp only
  by_cases e : i<2^rank p x y
  · left
    refine ⟨e,?_⟩
    rw [point,cell p x y i e,plain,decide_eq_false (by omega),place,Universal.entry_eq]
    decide
  have v : i=2^rank p x y := by omega
  right
  refine ⟨v,?_⟩
  rw [point,origin,show (start p x y).pc=Universal.entry from rfl,
    show (start p x y).y=0 from rfl,Weave.Counter.label,Weave.Counter.label,
    show Weave.Counter.address (rank p x y) 0=0 from Weave.Index.nil _,decide_eq_false (Nat.ne_of_gt a),
    decide_eq_true v,place,Universal.entry_eq]
  cases decide (i=Weave.Counter.address (rank p x y) (start p x y).x) <;> decide

theorem opening (i : Nat) (a : 0<i) (l : i≤2^rank p x y) :
    (tape p x y)[(stem i).length+2812]?=some (decide (i<2^rank p x y)) := by
  obtain ⟨z,e⟩ := block p x y i a l
  have b := shift p x y i a l
  dsimp only at b
  rw [e,List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    Alphabet.block,padding (Edge.bank_start _ _) _ _ _ (by omega)]
  exact congrArg some (decide_eq_decide.mpr (by omega))

theorem weave {u : Word} {i : Nat} {b : Bool} (h : u[i]?=some b) :
    (Weave.input u)[8*i]?=some (!b) := by
  induction u generalizing i with
  | nil => simp at h
  | cons x w ih =>
    cases i with
    | zero =>
      have e : x=b := Option.some.inj h
      subst x
      cases b <;> rfl
    | succ i =>
      have d : (Weave.letter x).length=8 := by cases x <;> rfl
      rw [Weave.input,List.flatMap_cons,List.getElem?_append_right (by rw [d];omega),d,
        show 8*(i+1)-8=8*i by omega]
      exact ih h

theorem first (i : Nat) (a : 0<i) (l : i≤2^rank p x y) :
    (Weave.input (tape p x y))[8*((i+1)*base+2812)]?=some (decide (i=2^rank p x y)) := by
  have h := weave (opening p x y i a l)
  rw [span] at h
  refine h.trans (congrArg some (Bool.eq_iff_iff.mpr ?_))
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  omega

end Rule30.TrackLyric.Half
