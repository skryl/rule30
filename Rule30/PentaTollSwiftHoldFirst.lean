import Rule30.PentaTollSwiftHoldGap
import Rule30.PentaCounterCost

/-! Exact first enabled slot, with the literal table of starting
symbols. The lower bound also holds at each multiple of P. -/
namespace Rule30.Penta.Toll.Swift.Hold.Prune
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 2000000

theorem table (n : Nat) : (Pitch.table n).length=3*(46*n) := by
  have h (u : List (Counter.Symbol (Fin n))) :
      (u.flatMap (fun a => [Triad.Token.base a,.relay a,.clear a])).length=3*u.length := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,List.length_nil,Nat.mul_succ]
      omega
  rw [Pitch.table,h,Counter.alphabet_length]

theorem width : Nine.fixed.depth=17 := by
  change (Pitch.table Universal.size).length.log2+1=17
  rw [table,Universal.size_eq]
  have e : (3*(46*719)).log2=16 := by
    apply Nat.eq_of_le_of_lt_succ
    · exact (Nat.le_log2 (by decide)).mpr (by decide)
    exact (Nat.log2_lt (by decide)).mpr (by decide)
  rw [e]

def indices := Literal.options.map ((Pitch.table Universal.size).idxOf ·)

theorem values : indices=[414,417,420,423,426,429,432,435,438,441,444,456,447,450,453,468] := by
  decide +kernel

def leastSlot := 25453526127320
def expand (n : Nat) := 81*Nine.pack (Penta.bits 17 n).reverse+20

theorem roots : Literal.options.map Nine.fixed.root=indices.map expand := by
  rw [indices,List.map_map]
  apply List.map_congr_left
  intro a _
  change 81*Nine.pack (Penta.bits Nine.fixed.depth ((Pitch.table Universal.size).idxOf a)).reverse+20=_
  rw [width]
  rfl

theorem least : leastSlot∈Literal.options.map Nine.fixed.root ∧
    (Literal.options.map Nine.fixed.root).all (fun k => decide (leastSlot≤k))=true := by
  rw [roots,values]
  decide +kernel

theorem enabled : accept leastSlot=true := by
  obtain ⟨a,b,r⟩ := List.mem_map.mp least.1
  rw [←r]
  exact Reach.start _ _ _ b

theorem bound {j : Nat} (a : accept j=true) : leastSlot≤j%Nine.fixed.period := by
  apply Reach.floor Nine.fixed Literal.options lamp _ _ _ a
  · intro u m
    exact of_decide_eq_true (List.all_eq_true.mp least.2 _ (List.mem_map.mpr ⟨u,m,rfl⟩))
  rw [width]
  decide +kernel

theorem quiet {x : Row} (e : Fits x cards) {j : Nat} (h : j%Nine.fixed.period<leastSlot) :
    receive cards x j=false ∧ ∀i,i<3 → voice x (3*j+i)=false := by
  have u : accept j=false := Bool.eq_false_iff.mpr fun b => Nat.not_le_of_lt h (bound b)
  refine ⟨by change (accept j && wire x j)=false;rw [u,Bool.false_and],?_⟩
  intro i l
  apply Bool.eq_false_iff.mpr
  intro b
  have q := heard e _ b
  rw [show (3*j+i)/3=j by omega,u] at q
  contradiction

end Rule30.Penta.Toll.Swift.Hold.Prune
