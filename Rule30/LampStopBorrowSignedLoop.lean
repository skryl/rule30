import Rule30.LampStopBorrowSignedRun

/-!
Repeating programs keep one generated register bit between laps.
All instructions and word operands repeat. The western period can
depend on the chosen program. It does not depend on that bit.
-/
namespace Rule30.LampStop.Borrow.Signed
open Diagonal (Digit Tape)
open Diagonal.Packets (readAt)
open Triple (route pack)
open HiddenTile.Relay (put)
open Grid.Revisit.PhaseCounter.Fork.Wake.Subtract
open Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Round (Stock)
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 3500

def loop (j : Int) (x : Row) (c : Bool) (p : Program) := mount j x c p.stock.stream
def control (p : Program) (c : Bool) : Nat → Bool
  | 0 => c
  | n+1 => p.eval (control p c n)
def time (p : Program) (n : Nat) := p.stock.size*n
def cursor (p : Program) (j : Int) (n : Nat) :=
  j+↑n*offset p.stock-↑(time p n)

variable {x : Row} {j : Int} {c : Bool} {p : Program}

theorem Active.rearm (h : Active x j c p.stock.stream) (l : 0<p.stock.body.length) :
    Active x j c (inputs p p.stock.stream) := by
  suffices e : inputs p p.stock.stream=p.stock.stream by rw [e];exact h
  funext t
  have a := finite p p.stock.stream (t+1)
  rw [Stock.emit,←p.stock.supplied l] at a
  have d := congrArg (fun w => w[t]?) a
  simpa only [List.getElem?_eq_getElem (show t<(pack (inputs p p.stock.stream)
    (p.stock.body.length+(t+1))).length by simp;omega),
    List.getElem?_eq_getElem (show t<(pack p.stock.stream (p.stock.body.length+(t+1))).length
    by simp;omega),Triple.pack_get,Option.some.injEq] using d

theorem Active.laps (h : Active x j c p.stock.stream) (l : 0<p.stock.body.length) (n : Nat) :
    Active (run x (time p n)) (cursor p j n) (Signed.control p c n) p.stock.stream := by
  induction n with
  | zero => simpa [time,cursor,Signed.control,run] using h
  | succ n ih =>
    have a : time p (n+1)=time p n+p.stock.size := Nat.mul_succ _ _
    have b : cursor p j (n+1)=seam p.stock (cursor p j n) := by
      rw [cursor,cursor,a,seam,Int.natCast_succ,Int.add_mul,Int.one_mul];omega
    rw [a,b,run_add,Signed.control]
    exact Active.complete p (ih.rearm l)

theorem repeated (p : Program) (l : 0<p.stock.body.length)
    (j : Int) (x : Row) (c : Bool) (n : Nat) :
    let y := run (loop j x c p) (time p n)
    let k := cursor p j n
    y (k+1)=control p c n ∧ ∀b m,
      run (put y (k+1) b) (time p m) (cursor p k m+1)=control p b m := by
  have a := Active.laps (p:=p) (mounted j x c p.stock.stream) l n
  exact ⟨a.control,fun b m => ((a.write b).laps l m).control⟩

theorem periodic (p : Program) : ∃a q : Nat,0<q ∧ a+q≤4^(4^p.stock.size) ∧
    ∀j i : Int,i<j-2*↑a → ∀(x y : Row) (c b : Bool),
      loop j x c p (i-2*↑q)=loop j y b p i := by
  obtain ⟨d,k,f,w,r⟩ := p.stock.periodic
  obtain ⟨a,q,l,s,e⟩ := Round.spatial r f
  refine ⟨a,q,l,Nat.le_trans s (Nat.pow_le_pow_right (by decide) w),?_⟩
  intro j i hi x y c b
  rw [loop,loop,mount,mount,Triple.Chain.supply,Triple.Chain.supply,if_pos (by omega),
    if_pos (by omega),Triple.Chain.attach,e.western j i hi]

end Rule30.LampStop.Borrow.Signed
