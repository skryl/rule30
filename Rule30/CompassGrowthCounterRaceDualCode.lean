import Rule30.CompassGrowthCounterRaceDualSim

/-!
The same binary pair and one selector bit launch both races.
Both exteriors are constant across all inputs. The initial X
register supplies the delay and a literal zero, with no lookup in
the source machine's control table.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
open Pulse (Word)
open Stop (detector)

def offset (x : Nat) : Int := 6-143*(47*↑(clock x)+13)

@[irreducible] def patch (x y : Nat) (b : Bool) :=
  List.ofFn fun i : Fin (firstSite (commands y)+1-offset x).toNat => board x y b (offset x+↑i.val)

def part : Word → List Bool
  | [] => []
  | b::w => patch (Growth.operands w).1 (Growth.operands w).2 b

def code : Encoding where
  left := Stop.exterior
  right := Watched.code.right
  start w := offset (Growth.operands w.tail).1
  data := part

variable (x y : Nat) (b : Bool)

theorem outside (i : Int) (l : i<offset x) : board x y b i=ether i := by
  have a : Queue.Flare.Socket (run (lower x) (change x)) 0 := by
    rw [complete]
    apply Stop.Wave.below high.live
    intro j h
    change j<13 at h
    rw [target,Growth.replace,if_neg (by omega)]
  have w := Queue.Flare.Back.past a.1
  rw [board,if_pos (by unfold offset at l;omega),
    w i (by unfold Queue.Flare.gate change;unfold offset at l;omega),ether]
  apply Queue.Flare.same
  unfold Queue.Flare.gate change clock
  omega

theorem blank (j : Int) (h : firstSite (commands y)<j) : board x y b j=false := by
  rw [board,if_neg (by rw [pointAt] at h;omega),rail,Line.seed,if_neg (by omega),if_neg (by omega)]

theorem encoded : code.row (Rates.input x y b)=board x y b := by
  have a : Growth.operands (Growth.input x y)=(x,y) := by
    simp [Growth.operands,Growth.input,Pulse.parsed,Tally.digits_eq]
  have l : code.start (Rates.input x y b)=offset x := by
    simp only [code,Rates.input,List.tail_cons,a]
  have m : code.data (Rates.input x y b)=patch x y b := by
    simp only [code,Rates.input,part,a]
  funext i
  rw [Encoding.row,l,m,show code.left=Stop.exterior by rfl,show code.right=Watched.code.right by rfl]
  split
  · rename_i h
    rw [Stop.exterior_read,outside _ _ _ _ h,ether]
    apply Queue.Flare.same
    unfold offset at *
    omega
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show offset x+↑(i-offset x).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [blank _ _ _ _ (by omega)]
  simp [Watched.code,Period.read]

theorem launch : simulation.Rel (initial x y b) (code.row (Rates.input x y b)) := by
  rw [encoded]
  exact starts x y b

theorem correct : Halts (Two.step program) (Two.stopped program) (initial x y b) ↔
    detector.eventually (code.row (Rates.input x y b)) :=
  simulation.correct (launch x y b)

def accepts (r : Nat) := r=1 ∨ r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=10

private theorem cycle (x : Nat) : phase x=phase (x%12) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have a : ∀ k : Fin 12,advance (phase k.val)=phase ((k.val+1)%12) := by decide +kernel
    rw [advance_phase,ih,show (x+1)%12=(x%12+1)%12 by omega]
    exact a ⟨x%12,by omega⟩

theorem releases (x : Nat) : out (phase x)=false ↔ accepts (x%12) := by
  rw [cycle]
  exact (by unfold accepts;decide +kernel : ∀ i : Fin 12,
    out (phase i.val)=false ↔ accepts i.val) ⟨x%12,by omega⟩

theorem behavior : detector.eventually (code.row (Rates.input x y b)) ↔
    (y≤x ∧ b=decide (y%2=1)) ∨ accepts (x%12) := by
  rw [encoded,verdict,Select.parity,releases]
  cases b <;> cases decide (y%2=1) <;> simp

theorem sourceHalts : Halts (Two.step program) (Two.stopped program) (initial x y b) ↔
    (y≤x ∧ b=decide (y%2=1)) ∨ accepts (x%12) := (correct _ _ _).trans (behavior _ _ _)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
