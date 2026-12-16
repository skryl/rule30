import Rule30.DoubleRelayBobbinTrackLatchEdgeDefs
import Rule30.DoubleRelayBobbinTrackLatchBellTurn

/-! A fourteen-command gap starting at phase four consumes the final
zero of a selected sweep. A machine carrying a final one through all
of these sweeps can only emit the pair on a halting execution. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
open Bell (Adj)
set_option Elab.async false

variable {P v : Word} {H : Prop} {i j : Nat}

theorem terminal (s : iterateSource CTS.next (initial P v) i=seed P) :
    Adj (initial P v) (i+20) (i+34) ∧
    (iterateSource CTS.next (initial P v) (i+20)).tape=Weave.input [false] := by
  have fire (k : Nat) : High (initial P v) (i+k) ↔
      k%40=0 ∨ k%40=10 ∨ k%40=20 ∨ k%40=34 := by
    rw [High,Code.plus,s,←high_iff P]; rfl
  refine ⟨⟨(fire 20).mpr (by decide),(fire 34).mpr (by decide),by omega,?_⟩,?_⟩
  · intro k a b
    rw [show k=i+(k-i) by omega,fire]
    omega
  rw [Code.plus,s,seed,half]
  rfl

theorem last_zero {s : State} (z : s.2≠[])
    (g : Adj (Weave.start (machine P).compile s) i j)
    (d : j-i=14) (l : i<8*s.2.length)
    (u : (iterateSource CTS.next (Weave.start (machine P).compile s) i).phase.val=4) :
    s.1=true ∧ s.2.getLast?=some false := by
  let x := Weave.start (machine P).compile s
  let y := Weave.pivot (machine P).compile s.1 (Weave.stream (machine P).compile s)
  have a : x.tape.length=8*s.2.length := Weave.length s.2
  have e : iterateSource CTS.next x x.tape.length=y := by rw [a];exact Weave.middleAt _ _
  have li : i<x.tape.length := by omega
  rcases g.cross (Bell.wordX z) (Bell.wordY P s.1 z) e li with b|⟨b,n,c,r⟩
  · have := b.2.1
    omega
  change Bell.endX (x.tape.length-i) at b
  change j=x.tape.length+n at r
  unfold Bell.endX at b
  unfold Bell.beginY at c
  have pos : i+8=8*s.2.length := by omega
  have ph := congrArg Fin.val (Timing.cut x i li).1
  change (iterateSource CTS.next x i).phase.val=((Weave.slot s.1).val+i)%8 at ph
  change (iterateSource CTS.next x i).phase.val=4 at u
  constructor
  · cases hs : s.1 with
    | true => rfl
    | false =>
      rw [hs,show (Weave.slot false).val=0 from rfl] at ph
      omega
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
  cases hf : s.2[s.2.length-1] with
  | false => rfl
  | true =>
    have hit : s.2[s.2.length-1]?=some true :=
      (List.getElem?_eq_getElem (by omega)).trans (congrArg some hf)
    have high := Shape.first_high hit
    rw [show 8*(s.2.length-1)+true.toNat=i+1 by change 8*(s.2.length-1)+1=i+1; omega] at high
    exact False.elim (g.2.2.2 (i+1) (by omega) (by omega)
      ((Timing.cut x (i+1) (by omega)).2.trans high))

theorem witness {s : State} (z : s.2≠[])
    (g : Adj (Weave.start (machine P).compile s) i j)
    (u : (iterateSource CTS.next (Weave.start (machine P).compile s) i).phase.val=4)
    (d : j-i=14) :
    ∃n, ((machine P).state s n).1=true ∧ ((machine P).state s n).2.getLast?=some false := by
  induction i using Nat.strongRecOn generalizing j s with
  | ind i ih =>
    by_cases l : i<8*s.2.length
    · exact ⟨0,last_zero z g d l u⟩
    let c := (machine P).compile
    let n := Weave.cost c s
    have len := List.length_pos_iff.mpr z
    have pos : 0<n := by unfold n Weave.cost;omega
    by_cases r : i<n
    · have a := g.drop _ (by omega : 8*s.2.length≤i) (Weave.middleAt c s)
      have b := Bell.middle_bound P s z a (by unfold n Weave.cost c at r;omega)
      omega
    have pass : iterateSource CTS.next (Weave.start c s) n=
        Weave.start c ((machine P).turn s) := by
      rw [show n=Weave.cost c s from rfl,Weave.step,(machine P).exactly]
    have nz : ((machine P).turn s).2≠[] := by
      have := retain P s
      exact List.length_pos_iff.mp (by omega)
    have phase : (iterateSource CTS.next (Weave.start c ((machine P).turn s)) (i-n)).phase.val=4 := by
      rw [←pass,←Code.plus,Nat.add_sub_of_le (by omega)]
      exact u
    obtain ⟨k,h⟩ := ih (i-n) (by omega) nz (g.drop n (by omega) pass) phase (by omega)
    exact ⟨1+k,by rw [Weave.Machine.advance];exact h⟩

theorem required (h : Emitter P v H) (s : ¬H → Last P v) (a : Adj (initial P v) i j)
    (u : i%8=4) (d : j-i=14) : H := by
  have z : v≠[] := fun e => h.ongoing 0 ((Weave.empty v).mpr e)
  have ph := (Clock.phase h i).trans u
  obtain ⟨n,b,c⟩ := witness (s:=(false,v)) z a ph d
  exact Classical.byContradiction (fun e => by rw [s e n b] at c; contradiction)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
