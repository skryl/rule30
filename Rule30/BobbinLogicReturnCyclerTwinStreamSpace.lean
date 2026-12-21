import Rule30.BobbinLogicReturnCyclerTwinStreamRepeat

/-! Polynomial size for a fixed call, including its literals and the
copies used to route the result. The bound depends on the whole template. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def reserve (e : Tape) := e++List.replicate 1620 0

theorem reserveSize (e : Tape) : (reserve e).length=e.length+1620 := by
  rw [reserve,List.length_append,List.length_replicate]

theorem bridgeSize (b : Bool) : (bridge b).length≤1620 := by
  exact Drift.size (Drift.flat 5) (phases b) [] (by cases b <;> rfl)

theorem bridgeRoom (e : Tape) {n m : Nat} (a : n≤m) (b : Bool) :
    (pin n bridge b).length≤10*allowance (reserve e) m := by
  have j (d) : (Drift.deposit n (bridge d)).length≤allowance (reserve e) m :=
    room _ a (Nat.le_trans (bridgeSize d) (by rw [reserveSize];omega))
  rw [pin,List.length_append,Energy.size,pad,List.length_replicate]
  have i := j b
  have k := j (!b)
  change _+0+_≤_
  omega

theorem bufferRoom (e : Tape) {n m : Nat} (w : Word) (a : n+5*w.length≤m) :
    (buffer e n w).length≤(20*w.length+5)*allowance (reserve e) m := by
  induction w generalizing n with
  | nil =>
    rw [buffer,Energy.size,List.length_nil]
    have i := room (reserve e) (show n≤m by omega) (u:=e) (by rw [reserveSize];omega)
    change _+0≤5*_
    omega
  | cons b w ih =>
    rw [List.length_cons] at a
    have j := ih (n:=n+5) (by omega)
    have c : n≤m := by omega
    have f := pinRoom (reserve e) c (f:=firstField) (by decide) b
    have g := bridgeRoom e c b
    rw [buffer,List.length_append,List.length_append,List.length_cons,
      show 20*(w.length+1)+5=20*w.length+5+20 by omega,Nat.add_mul]
    omega

def estimate (r k : Nat) : Template → Nat
  | .text e => (20*k+5)*allowance (reserve e) (5*k)
  | .copy => 5*r
  | .append a b => estimate r k a + estimate r k b

theorem rawSize (v w : Word) (t : Template) :
    (raw v w t).length≤estimate v.length w.length t := by
  induction t with
  | text u => exact bufferRoom u (n:=0) w (by omega)
  | copy =>
    rw [raw,Energy.size,bank,List.length_map,estimate]
    exact Nat.le_refl _
  | append a b ia ib =>
    rw [raw,List.length_append,estimate]
    exact Nat.add_le_add ia ib

theorem space (c : Call) (v w : Word) :
    (input c v w).length≤estimate v.length w.length (program (code c))+
      (20*w.length+5)*allowance [] (5*w.length) := by
  rw [input,rawInput,build,List.length_append]
  exact Nat.add_le_add (rawSize ..) (piecesRoom _ _ (by omega))

theorem same (c : Call) (v w z : Word) (l : w.length=z.length) :
    (input c v w).length=(input c v z).length := sameWidth _ _ _ _ l

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel
