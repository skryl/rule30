import Rule30.TwoSixValveNative

/-!
A calibrated board fixes the tap addresses from the first
eight key bits. The unknown suffix can have arbitrary length.
-/
namespace Rule30.Two.Six.Valve.Native
open Ray.Field (Board Calibrated)
open Packet (evolve)
open Ruler (frame)

/-- Whole suffix to the east of the cut, including the cut. -/
def Shows (x : Row) (v : Nat) := ∀ i : Nat, v.testBit i=x (-10+i)

variable {x : Row} {v : Nat} {s : Board} {q : Bool}

theorem Shows.after (h : Shows x v) (t : Nat) : Shows (frame x t) (evolve v t) := by
  intro i
  have e : Packet.Has x (-10) (i+1+2*t) v := fun j _ => h j
  rw [e.after (m:=i+1) t (Nat.le_refl _) i (by omega),frame]
  congr 1;omega

theorem seeded {w : List Bool} (e : pre q<+:w) :
    Shows (Loader.seed w).row (start q) := by
  obtain ⟨u,rfl⟩ := e
  have a : ∀ j≥-2, (Loader.seed (pre q++u)).row j=(Loader.seed (pre q)).row j := by
    intro j l
    rw [Loader.upper _ _ l,Loader.upper _ _ l]
  have b : ∀ t<(pre q).length, run (Loader.seed (pre q++u)).row t (-3)=
      run (Loader.seed (pre q)).row t (-3) := by
    intro t l
    rw [Loader.emitted _ _ (by simp;omega),Loader.emitted _ _ l,List.getElem_append_left l]
  intro i
  rw [←packed,Loader.packed,Loader.determined _ a b _ (by rw [pre_length];omega)]
  rw [Loader.west,pre_length];rfl

theorem taps (h : Calibrated s) (e : Shows s.row (start q)) (i : Fin 10) :
    s.tap i.val= -10+index i := by
  let n := 2^i.val
  have u (k : Nat) :
      (frame s.row n (-10+index i+k) ^^ s.row (-10+index i+k))=(1:Nat).testBit k := by
    have y := congrArg (fun z : Nat => z.testBit k) (rightmost q i)
    simp only [Nat.testBit_shiftRight,Nat.testBit_xor] at y
    rw [show -10+(index i:Int)+k= -10+↑(index i+k:Nat) by omega,←e,←e.after]
    exact y
  apply Rightmost.unique (h.rays i.val)
  rw [Nat.one_mul]
  constructor
  · have f := u 0
    simp only [Int.natCast_zero,Int.add_zero,show (1:Nat).testBit 0=true by decide] at f
    intro eq
    rw [show frame s.row n _=_ from eq] at f
    simp at f
  intro j l
  let k := (j-(-10+(index i:Int))).toNat
  have p : 0<k := by unfold k;omega
  have f := u k
  rw [show -10+(index i:Int)+k=j by unfold k;omega,
    Nat.testBit_lt_two_pow (show 1<2^k from Nat.one_lt_two_pow (by omega))] at f
  change frame s.row n j=s.row j
  cases a : frame s.row n j <;> cases b : s.row j <;> simp_all

theorem cycles (h : Shows x (start q)) (t : Nat) :
    Shows (frame x t) (evolve (start q) (t%2^10)) := by
  have r (k : Nat) : Shows (frame x (2^10*k)) (start q) := by
    induction k with
    | zero => simpa [Ruler.origin] using h
    | succ k ih =>
      rw [Nat.mul_succ,Ruler.add]
      have u := ih.after (2^10)
      rw [period] at u
      exact u
  have u := (r (t/2^10)).after (t%2^10)
  rw [←Ruler.add,Nat.div_add_mod] at u
  exact u

end Rule30.Two.Six.Valve.Native
