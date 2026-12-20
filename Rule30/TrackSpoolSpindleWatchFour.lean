import Rule30.TrackSpoolSpindleWatchPair

/-!
An 18-cell adapter converts both generated operands to an active
four-state packet. The low eight sites are clear for the next
operation. The other four expose XOR, NAND, XNOR and the first
operand. A single tick over two blank sites swaps the operands.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four
open Ruler (frame)
open HiddenTile (Strip)
open StripPlan (Part)
open Quotient.Delay.Select (advance steps)
set_option maxRecDepth 18000
set_option maxHeartbeats 11000000
set_option Elab.async false

abbrev State := Fin 4
def state (a b : Bool) : State :=
  ⟨2*a.toNat+b.toNat,by cases a <;> cases b <;> decide⟩
def fst (q : State) := q.val.testBit 1
def snd (q : State) := q.val.testBit 0
def word (q : State) : Nat := match q with
  | 0 => 0x600
  | 1 => 0x300
  | 2 => 0xb00
  | _ => 0xc00
def Port (x : Row) (j : Int) (q : State) := Strip x j 12 (word q)
def adapter : Part := ⟨18,12,0x2a44a,by decide,by decide⟩
def swap : Part := ⟨2,1,0,by decide,by decide⟩

theorem start : ∀a b : Bool,∀u : Fin 64,
    advance (2^18*(4096*u.val+pair a b)+adapter.code) 12%4096=word (state a b) := by
  decide +kernel

theorem readout : ∀q : State,word q<4096 ∧ word q%256=0 ∧
    (word q).testBit 8=(fst q ^^ snd q) ∧ (word q).testBit 9=(!(fst q && snd q)) ∧
    (word q).testBit 10=(!(fst q ^^ snd q)) ∧ (word q).testBit 11=fst q ∧
    advance (4*word q) 1%4096=word (state (snd q) (fst q)) := by
  decide +kernel

variable {x : Row} {j : Int} {a b : Bool} {q : State} {ps : List Part}

theorem receive (h : Pair x j a b) (s : StripPlan.Ready x j (adapter::ps)) :
    Port (frame x 12) (j-18) (state a b) ∧ StripPlan.Ready (frame x 12) (j-18) ps := by
  obtain ⟨u,v⟩ := Burst.room h (by cases a <;> cases b <;> decide) 6
  have z := HiddenTile.Pace.join s.first v adapter.bound
  refine ⟨(steps z 12).trim (Nat.le_refl _) (start a b u),s.again ?_⟩
  intro i l
  change i+18<24 at l
  rw [h i (by omega)]
  exact (by decide : ∀a b : Bool,∀i : Fin 6,(pair a b).testBit i.val=false) a b ⟨_,by omega⟩

theorem Port.clear (h : Port x j q) (i : Nat) (l : i<8) : x (j+↑i)=false := by
  rw [h _ (by omega)]
  have z := congrArg (fun p : Nat => p.testBit i) (readout q).2.1
  change (word q%2^8).testBit i=(0:Nat).testBit i at z
  rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] at z
  exact z.trans (by simp)

theorem Port.raw (h : Port x j q) :
    x (j+8)=(fst q ^^ snd q) ∧ x (j+9)=(!(fst q && snd q)) ∧
    x (j+10)=(!(fst q ^^ snd q)) ∧ x (j+11)=fst q := by
  obtain ⟨_,_,r,s,t,v,_⟩ := readout q
  exact ⟨(h 8 (by decide)).trans r,(h 9 (by decide)).trans s,
    (h 10 (by decide)).trans t,(h 11 (by decide)).trans v⟩

theorem Port.swap (h : Port x j q) (s : StripPlan.Ready x j (swap::ps)) :
    Port (frame x 1) (j-2) (state (snd q) (fst q)) ∧ StripPlan.Ready (frame x 1) (j-2) ps := by
  have z := HiddenTile.Pace.join s.first h Four.swap.bound
  refine ⟨(steps z 1).trim (Nat.le_refl _) (readout q).2.2.2.2.2.2,
    s.again (fun _ l => False.elim ?_)⟩
  change _+2<2 at l
  omega

end Rule30.TrackSpool.Spindle.Watch.Four
