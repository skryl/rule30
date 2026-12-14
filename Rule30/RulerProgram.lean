import Rule30.Ruler

/-!
Insert an arbitrary weighted trit program into the same B background.
Add one merge packet to distinguish state 1 from the other two states.
One physical copy supplies every execution. A packet acts on the bit
at each exposed ruler tap, with the same local timing for either output.
The period bound is exponential in the program width.
-/
namespace Rule30.Ruler.Program
open Packet Weighted
open CountRail (beats)
open Engine

def program (u : List Op) := u ++ [2]
def bit (u : List Op) (q : Q) := decide (Square.finish u q ≠ 1)
def length (u : List Op) := cells (program u) + 16

theorem out (u : List Op) (q : Q) :
    Square.finish (program u) q = pulse (bit u q) := by
  rw [program,(Square.append u [2] q).1,bit]
  exact (show ∀ v, Square.finish [2] v = pulse (decide (v ≠ 1)) by decide +kernel) _

/-- The right background has the same phase for every program. -/
def encode (u : List Op) (q : Q) : Row := fun j =>
  if j < ↑(length u) then initial (cells (program u)) q (program u) j else background j

variable (u : List Op) (q : Q)

theorem fixed_tails (j : Int) (h : j < 0 ∨ ↑(length u) ≤ j) :
    encode u q j = background j := by
  rw [encode]
  split
  · rename_i hi
    rw [(tails (↑(cells (program u))) q (program u)).1 _ (by omega),background]
    congr 1
    omega
  · rfl

theorem ready : Ready (encode u q) (↑(cells (program u))) q (program u) := by
  constructor
  · apply tape_of_back
    intro i
    rw [encode,if_pos (by unfold length; omega),initial,if_pos (by omega)]
    congr 1
    omega
  · intro i hi
    rw [encode,if_pos (by unfold length; omega)]
    exact (initialized _ _ _).reg i hi

def period := 2^(length u+40)*(19*(program u).length+1)

private theorem cost (p : List Op) (r : Q) : beats p r ≤ 19*p.length := by
  induction p generalizing r with
  | nil => exact Nat.le_refl 0
  | cons c p ih =>
    have one : units c r ≤ 19 := by exact (show ∀ c r, units c r ≤ 19 by decide) _ _
    have := ih (act c r)
    rw [beats,List.length_cons]
    omega

private theorem time_ok : beats (program u) q < period u := by
  have bound : 19*(program u).length+1 ≤ period u :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have := cost (program u) q
  omega

private theorem loop (k t : Nat) (j : Int) (h : -40 ≤ j) :
    frame (encode u q) (t+12*period u*k) j = frame (encode u q) t j := by
  have tail (a : Int) (ha : a < 0) :
      Cascade.frame (encode u q) (↑(length u)-1) (0+12) a =
      Cascade.frame (encode u q) (↑(length u)-1) 0 a := by
    have z := same (x:=encode u q) (y:=background) (a:=↑(length u))
      (fun b hb => fixed_tails _ _ _ (.inr hb)) (12*1) (↑(length u)-1-a) (by omega)
    rw [steady] at z
    unfold Cascade.frame
    rw [run,show ↑(length u)-(1:Int)+↑(0+12:Nat)-a =
      ↑(length u)-1-a+↑(12*1:Nat) by omega,
      show ↑(length u)-(1:Int)+↑(0:Nat)-a = ↑(length u)-1-a by omega, fixed_tails u q _ (by omega)]
    exact z
  have step (r : Nat) :
      frame (encode u q) (r+12*2^(length u+40)) j = frame (encode u q) r j := by
    have z := Cascade.repeat_from_tail _ _ _ _ tail (length u+40) r
      (↑(length u)-1-j) (by omega)
    simp only [Cascade.frame,Nat.zero_add] at z
    unfold frame
    rwa [show ↑(length u)-(1:Int)+↑(r+12*2^(length u+40))-(↑(length u)-1-j) =
      j+↑(r+12*2^(length u+40)) by omega,
        show ↑(length u)-(1:Int)+↑r-(↑(length u)-1-j) = j+↑r by omega] at z
  have many (n : Nat) :
      frame (encode u q) (t+12*2^(length u+40)*n) j = frame (encode u q) t j := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,step,ih]
  unfold period
  rw [← Nat.mul_assoc 12,Nat.mul_assoc (12*2^(length u+40))]
  exact many _

def machine : Engine where
  x := encode u q
  period := period u
  delay := beats (program u) q
  flag := bit u q
  fast := time_ok _ _
  reset := by
    intro j hj
    simpa [origin] using loop u q 1 0 j (by omega)
  left := by
    intro k i hi
    rw [fixed_tails _ _ _ (by omega),background]
    congr 1
    omega
  launch := by
    have done := Square.execute _ _ (ready u q)
    rw [CountRail.ticks,out,show ↑(cells (program u))+(↑(12*beats (program u) q):Int)-
      ↑(cells (program u)) = ↑(12*beats (program u) q) by omega] at done
    exact done

/-- Every checkpoint trit on every execution. No second copy of the
prefix, suffix or register is used. -/
theorem replay (v w : List Op) (h : program u = v++w) (k : Nat) :
    let t := Square.duration v q
    let T := t+12*period u*k
    Has (run (encode u q) T) (↑(cells w)+↑T) 16 (trit.state (Square.finish v q)) := by
  have act (a : List Op) (r : Q) (x : Row) (j : Int)
      (start : Ready x j r (a++w)) :
      Ready (run x (Square.duration a r)) (j+↑(Square.duration a r)-↑(cells a))
        (Square.finish a r) w := by
    induction a generalizing x j r with
    | nil => simpa [Square.duration,Square.finish,cells,run]
    | cons c a ih =>
      rw [List.cons_append] at start
      have z := ih _ _ _ start.next
      rw [← run_add] at z
      rw [Square.duration,Square.finish,cells,
        show j+↑(12*units c r + Square.duration a (Weighted.act c r))-
          ↑(width c+cells a) = j+↑(12*units c r)-↑(width c)+
          ↑(Square.duration a (Weighted.act c r))-↑(cells a) by omega]
      exact z
  have source := ready u q
  rw [h] at source
  have z := (act v _ _ _ source).reg
  rw [(Square.append v w q).2.2] at z
  dsimp only
  intro i hi
  have eq := loop u q k (Square.duration v q) (↑(cells w)+↑i) (by omega)
  unfold frame at eq
  rw [z i hi,show ↑(cells v+cells w)+(↑(Square.duration v q):Int)-↑(cells v)+↑i =
       ↑(cells w)+↑i+↑(Square.duration v q) by omega,← eq]
  congr 1
  omega

theorem read (i m : Nat) :
    let e := machine u q
    let t := e.spacing i*m+e.meet (e.tap i)
    run (encode u q) t (site (e.tap i)+↑t) = (bit u q ^^ decide (m%2=1)) :=
  (machine u q).xor_read i m

theorem odd_read (i m : Nat) :
    let e := machine u q
    let t := e.spacing i*(2*m+1)+e.meet (e.tap i)
    run (encode u q) t (site (e.tap i)+↑t) = decide (Square.finish u q = 1) := by
  dsimp only
  rw [read,bit]
  by_cases r : Square.finish u q = 1 <;> simp [r]

end Rule30.Ruler.Program
