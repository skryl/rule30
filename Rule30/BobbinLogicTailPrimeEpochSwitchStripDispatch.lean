import Rule30.BobbinLogicTailPrimeEpochSwitchStripPins

/-! Simultaneous physical readout and first move on the same orbit.
The three delay cases use the two tested operands. The neighboring
NAND and equality bits are also available directly. -/
namespace Rule30.WriteChain.Strip

theorem Paint.forward {x : Row} {i : Nat} {w : Word} (h : Paint x i w) (t : Nat) :
    Paint (run x t) i (Strip.forward w t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.next

theorem atTake (w : Word) {i n : Nat} (l : i<n) : atBit (w.take n) i=atBit w i := by
  induction i generalizing w n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => cases w <;> rfl
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases w with
      | nil => rfl
      | cons a w => exact ih w (by omega : i<n)

namespace Launch.Pins

def date (k : Nat) := 4+2*count k+9

def stage (k : Nat) (b q : Bool) (v : Word) :=
  forward (stock 0 b (body b (state b q v) (count k))) 9

def dispatch (b q : Bool) : Nat := if q then if b then 8 else 7 else 4

theorem positioned (k : Nat) (b q : Bool) (v : Word) :
    Paint (run (seed (install k b q v)) (date k)) (5+count k) (stage k b q v) ∧
    evolve (install k b q v) (date k)=trim (stage k b q v) := by
  have l := Nat.le_refl (count k)
  have x := running (install k b q v) (4+2*count k)
  obtain ⟨e,p,_⟩ := arrived (2*k+2) b (guard q v) l
  change evolve (install k b q v) (4+2*count k)=
    stock (count k-count k) b (body b (state b q v) (count k)) at e
  change place (install k b q v) (4+2*count k)=5+count k at p
  rw [Nat.sub_self] at e
  rw [e,p] at x
  constructor
  · rw [date,run_add]
    exact x.forward _
  rw [date,add,e,stage,extension,unpad]
  exact (clean _).symm

theorem port (k : Nat) (b q : Bool) (v : Word) {j : Nat} (l : j<7) :
    run (seed (install k b q v)) (date k) (↑(date k)+↑j)=atBit (output b q) (j+2) := by
  have g := (positioned k b q v).1.2 (j+2)
  rw [show (2:Int)*↑(5+count k:Nat)+1+↑(j+2:Nat)=↑(date k)+↑j by unfold date;omega] at g
  rw [g,←atTake _ (show j+2<9 by omega)]
  exact congrArg (fun w => atBit w (j+2)) (table k b q v)

theorem gates (k : Nat) (b q : Bool) (v : Word) :
    let t := date k
    let x := run (seed (install k b q v)) t
    x (↑t+1)=(q && !b) ∧ x (↑t+3)=q ∧ x (↑t+4)=(!q || b) ∧
    x (↑t+5)=(!(q && b)) ∧ x (↑t+6)=(q == b) :=
  ⟨port k b q v (show 1<7 by decide),port k b q v (show 3<7 by decide),
    port k b q v (show 4<7 by decide),port k b q v (show 5<7 by decide),
    port k b q v (show 6<7 by decide)⟩

private theorem delayed (b q : Bool) (w : Word) :
    Delay (trim (output b q++w)) (dispatch b q) := by
  cases q with
  | false =>
    have h : Pair (trim (output b false++w)) true false := ⟨⟨rfl,rfl⟩,rfl,rfl⟩
    exact h.delay4
  | true =>
    cases b with
    | false =>
      let u := trim (output false true++w)
      have s : skip u=0 := sign _ rfl rfl
      have h : Pair (tick u) false true := by
        rw [holds s]
        exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩
      exact h.delay6.wait s (by decide)
    | true =>
      have h : Pair (trim (output true true++w)) true true := ⟨⟨rfl,rfl⟩,rfl,rfl⟩
      exact h.branch

theorem moves (k : Nat) (b q : Bool) (v : Word) :
    Delay (evolve (install k b q v) (date k)) (dispatch b q) := by
  have e := List.take_append_drop 9 (stage k b q v)
  have p : (stage k b q v).take 9=output b q := table _ _ _ _
  rw [p] at e
  rw [(positioned k b q v).2,←e]
  exact delayed _ _ _

theorem branch (k : Nat) (b q : Bool) (v : Word) :
    let t := date k
    let u := install k b q v
    let x := run (seed u) t
    Delay (evolve u t) (if x (↑t+3) then if x (↑t+4) then 8 else 7 else 4) ∧
    (x (↑t+5)=false ↔ dispatch b q=8) ∧ (∀m,Live u m) := by
  obtain ⟨_,r,s,p,_⟩ := gates k b q v
  dsimp only
  rw [r,s,p]
  refine ⟨?_,?_,(stamped _ _ _).live⟩
  · have h := moves k b q v
    cases b <;> cases q <;> exact h
  cases b <;> cases q <;> decide

end Launch.Pins
end Rule30.WriteChain.Strip
