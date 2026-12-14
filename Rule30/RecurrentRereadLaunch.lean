import Rule30.RecurrentReread

/-!
The starting point is the output row of a completed two-pass write.
The single changed cell, when present, is the low output itself.
-/
namespace Rule30.Recurrent.Reread
open Append (Kind kind delays slotAt stage)

def start (x : Row) (k : Kind) : Row :=
  fun i => Ruler.frame x (13*turns k-Append.time k) (i-19*(turns k:Int))

def edit (x : Row) (k : Kind) (e : Bool) := Dual.mark x (slotAt k false) e

theorem mark_right (x : Row) (t : Nat) (j : Int) (e : Bool) :
    Dual.mark (Ruler.frame x t) j e =
      fun i => Dual.mark (run x t) (j+↑t) e (i-(-(t:Int))) := by
  funext i
  cases e <;> simp [Dual.mark,toggle,Ruler.frame]

theorem prior (x : Row) (e : Bool) :
    start (edit (Ruler.frame x 59) .loaded e) .loaded = frame (Dual.sends x false e e) 17 := by
  have h : Dual.passed x false (Dual.low e e) (Dual.high e e) (Dual.last e e) =
      Dual.mark (run x 59) 50 e := by
    cases e <;> simp only [Dual.passed,Dual.low,Dual.high,Dual.last,Dual.changedPair,
      Dual.unmarked] <;> rfl
  funext j
  rw [start,edit,mark_right,Ruler.frame,translate,Dual.sends,Dual.complete,h]
  unfold frame Dual.settled
  rw [translate,← run_add,translate,← run_add]
  change run (Dual.mark (run x 59) 50 e) 1410 _ = run (Dual.mark (run x 59) 50 e) 1410 _
  congr 1
  simp [turns,Append.time]
  omega

theorem room (m i : Nat) : 49 ≤ 8*delays m i := by
  have a : 525 ≤ Append.mult (kind m i) (kind m (i+1)) := by
    have := Append.ticks (kind m i)
    unfold Append.mult
    omega
  have b : 3 ≤ Append.quotient (Append.epoch m i) := by
    have := Append.unit (Append.epoch m i)
    omega
  have := Nat.mul_le_mul a b
  unfold delays Append.gap
  omega

theorem loaded {x y : Row} {p : Dual.Command} {g : Bool} {n : Nat}
    (r : Dual.Setup x (Line.clock n y) p g) (le : 49 ≤ n) (e : Bool) :
    Receiver (start (edit (Ruler.frame x 59) .loaded e) .loaded)
      .loaded ((Dual.write2 p g).1 ^^ e) := by
  have a := r.direct false e e
  have h : Dual.transmit p g false e e = ((Dual.write2 p g).1 ^^ e) := by
    cases e <;> simp [Dual.transmit,Dual.low,Dual.last]
  rw [h,show n = 17+(32+(n-49)) by omega,Line.clock_add,Line.clock_add] at a
  rw [prior]
  exact ⟨_,a.skip⟩

theorem extra (x : Row) :
    Append.restore x true true 133 = frame (Append.restore x true true 132) 1 := by
  funext i
  have t (y : Row) : frame y 1 i = Ruler.frame y 13 (i-19) := by
    rw [frame,Ruler.frame]
    congr 1
    omega
  rw [t,Append.restore]
  unfold Append.restore
  rw [Line.translated_right,← Ruler.add]
  congr 1
  omega

theorem lift {x : Row} {g : Bool} (h : Ready x (Line.signal g)) (w : Bool) (d : Nat)
    (room : 128 ≤ d) (off : d%8=4) (e : Bool) :
    Ready (Append.restore (edit (Ruler.frame x (Append.stop w)) (.add w) e) w true d)
      (Line.signal ((!g) ^^ e)) := by
  cases e
  · rw [Bool.xor_false]
    change Ready (Append.restore (Ruler.frame x (Append.stop w)) w true d) _
    rw [Append.original _ _ _ room]
    exact Append.send h d off
  · rw [show ((!g) ^^ true) = !(g ^^ !false) by cases g <;> rfl]
    exact Append.handoff h w true false d room off

theorem fresh {x : Row} {g : Bool} (h : Ready x (Line.signal g)) (w e : Bool) :
    Receiver (start (edit (Ruler.frame x (Append.stop w)) (.add w) e) (.add w))
      (.add w) ((!g) ^^ e) := by
  apply receiver
  cases w
  · exact lift h false 196 (by decide) (by decide) e
  · change Ready (Append.restore _ true true 133) _
    rw [extra]
    exact (lift h true 132 (by decide) (by decide) e).after 1

def output (ps : List Dual.Command) (a b : Bool) (i : Nat) :=
  Ruler.frame (stage ps a b i) (Append.time (kind ps.length i))

theorem launch (ps : List Dual.Command) (a b : Bool) (i : Nat) (e : Bool) :
    let k := kind ps.length i
    let y := output ps a b i
    Receiver (start (edit y k e) k) k (y (slotAt k false) ^^ e) := by
  dsimp only [output]
  rcases Nat.lt_or_ge i ps.length with lt|ge
  · rw [Append.short lt,Append.earlier _ _ _ _ (by omega)]
    have u := List.getElem?_eq_getElem lt
    have p := (Dual.passes (delays ps.length) ps a b i u).2.2.1
    rw [Dual.output] at p
    have f := congrArg Prod.fst p
    dsimp only at f
    rw [show Ruler.frame (Dual.visit (delays ps.length) ps a b i) (Append.time .loaded)
       (slotAt .loaded false) = _ from f]
    exact loaded ((Dual.active _ _ _ _ _).setup u) (room _ _) e
  · let w := decide ((i-ps.length)%2=1)
    have k : kind ps.length i = .add w := if_neg (by omega)
    rw [k,Append.time,slotAt]
    have h := Append.ready ps a b i k
    have f := congrArg Prod.fst (Append.second_visit h w)
    dsimp only [Append.readout,Append.result] at f
    rw [f]
    exact fresh h w e

end Rule30.Recurrent.Reread
