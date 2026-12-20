import Rule30.GridRevisitPhaseForkXorInput

/-!
A single queried bit is sufficient for arbitrarily many subsequent
fetches. Each live tap gives a second raw cell 383 ticks later, which
distinguishes armed from suppressed. A diagnostic write to any tap
updates all future values and their physical spacetime coordinates.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Xor
open HiddenFollow HiddenFollow.Phase HiddenTile
open Pair (Bits)
open Ruler (frame)
open Relay (put)

def time (k : Nat) (d : Bool) (f : Bits) (n : Nat) := first k + elapsed d f n
def site (k : Nat) (d : Bool) (f : Bits) (n : Nat) : Int :=
  -675-5511*↑n+↑(time k d f n)

variable {x y : Row} {j m : Int} {t r p : Nat} {q w f : Bits} {d b : Bool} {k : Nat}

private theorem move (a : ∀i,x i=y (i+m)) (h : Strip x j r p) :
    Strip y (j+m) r p := by
  intro i l
  rw [show j+m+↑i=j+↑i+m by omega,←a]
  exact h i l

private theorem tail_move (a : ∀i,x i=y (i+m)) (h : Tail x j p b) :
    Tail y (j+m) p b := by
  rw [Tail,Plate,Fetch.Stock,show j+m-3579=j-3579+m by omega,
    show j-3579+m-↑(width pad)=j-3579-↑(width pad)+m by omega]
  exact ⟨move a h.1,move a h.2⟩

theorem Live.physical (h : Live (frame x t) j d f) : Live (run x t) (j+↑t) d f := by
  have a : ∀i, frame x t i=run x t (i+↑t) := fun _ => rfl
  refine ⟨?_,tail_move a h.2.1,?_⟩
  · obtain ⟨s,v⟩ := h.1
    have e : Fir.view (frame x t) j=Fir.view (run x t) (j+↑t) := by
      funext i
      rw [Fir.view,frame,Fir.view,show j+↑t+i=j+i+↑t by omega]
    rw [e] at v
    exact ⟨s,v⟩
  intro n
  have u := h.2.2 n
  refine ⟨⟨?_,trivial⟩,?_⟩
  · rw [show j+↑t-4317-5511*↑n-↑(span true)=j-4317-5511*↑n-↑(span true)+↑t by omega]
    exact move a u.1.1
  rw [show j+↑t-4317-5511*↑n-1194=j-4317-5511*↑n-1194+↑t by omega]
  exact tail_move a u.2

theorem Live.arms (h : Live x j d f) : run x 383 (j+383)=(!d) := by
  have u := Fetch.after_tap h.1
  cases d with
  | false =>
    obtain ⟨v,w',z⟩ := (u.1 383 (by decide)).small
    have b' : ∀a : Fin 4, eff a.val=pair (531+383) → a.val.testBit 0=true := by decide
    have y' := w' 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at y'
    exact y'.trans (b' v z)
  | true =>
    have z := u.2.1 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at z
    exact z.trans (by decide)

theorem generated (w f : Bits) (h : Delay.Latch.First q k) (n : Nat) :
    Live (run (machine q w f) (time k (w k) f n)) (site k (w k) f n-519)
      (value (w k) f n) (drop f n) := by
  have z := (begin w f h).iterate n
  rw [←Ruler.add] at z
  have u := z.physical
  rw [show -1194-5511*↑n+↑(first k+elapsed (w k) f n : Nat)=site k (w k) f n-519 by
    unfold site time;omega] at u
  exact u

theorem orbit (w f : Bits) (h : Delay.Latch.First q k) (n : Nat) :
    let x := machine q w f
    let t := time k (w k) f n
    let i := site k (w k) f n
    let v := value (w k) f n
    run x t i=v ∧ run x (t+383) (i-136)=(!v) ∧
    time k (w k) f (n+1)=t+period v ∧
    run x (t+period v) (i-5511+↑(period v))=(v ^^ x (operand n)) := by
  dsimp only
  have g := generated w f h n
  have y' := g.1.raw
  have z := g.arms
  rw [Int.sub_add_cancel] at y'
  rw [←run_add,show site k (w k) f n-519+383=site k (w k) f n-136 by omega] at z
  have a : time k (w k) f (n+1)=time k (w k) f n+period (value (w k) f n) := by
    unfold time elapsed period
    rw [charge];omega
  refine ⟨y',z,a,?_⟩
  have r := (generated w f h (n+1)).1.raw
  rw [Int.sub_add_cancel,value,a,show site k (w k) f (n+1)=
    site k (w k) f n-5511+↑(period (value (w k) f n)) by unfold site;rw [a];omega] at r
  rw [pin]
  exact r

theorem causal (w f : Bits) (h : Delay.Latch.First q k) (n m : Nat) (b : Bool) :
    let i := site k (w k) f n
    let y := put (run (machine q w f) (time k (w k) f n)) i b
    let dt := elapsed b (drop f n) m
    let v := value b (drop f n) m
    run y dt (i-5511*↑m+↑dt)=v ∧
    run y (dt+383) (i-5511*↑m+↑dt-136)=(!v) := by
  dsimp only
  have a := (generated w f h n).write b
  rw [Int.sub_add_cancel] at a
  have z := (a.iterate m).physical
  have r := z.1.raw
  have u := z.arms
  rw [show site k (w k) f n-519-5511*↑m+↑(elapsed b (drop f n) m)+519=
    site k (w k) f n-5511*↑m+↑(elapsed b (drop f n) m) by omega] at r
  rw [←run_add,show site k (w k) f n-519-5511*↑m+↑(elapsed b (drop f n) m)+383=
    site k (w k) f n-5511*↑m+↑(elapsed b (drop f n) m)-136 by omega] at u
  exact ⟨r,u⟩

theorem retain (d : Bool) (n : Nat) :
    value d (fun _ => false) n=d ∧ elapsed d (fun _ => false) n=period d*n := by
  induction n with
  | zero => simp [value,elapsed,charge]
  | succ n ih =>
    rw [value,ih.1,Bool.xor_false,Nat.mul_succ,←ih.2]
    unfold elapsed period
    rw [charge,ih.1]
    exact ⟨rfl,by omega⟩

theorem forever (w : Bits) (h : Delay.Latch.First q k) (n : Nat) :
    let x := machine q w (fun _ => false)
    let t := first k+period (w k)*n
    let i : Int := -675-5511*↑n+↑t
    run x t i=w k ∧ run x (t+383) (i-136)=(!w k) := by
  have a := orbit w (fun _ => false) h n
  dsimp only [time,site] at a ⊢
  rw [(retain (w k) n).1,(retain (w k) n).2] at a
  exact ⟨a.1,a.2.1⟩

end Rule30.Grid.Revisit.PhaseCounter.Fork.Xor
