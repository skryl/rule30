import Rule30.RecurrentAppendBoard
import Rule30.RecurrentAppendHit

/-!
Every append uses two writes and creates a future selector. The
same recurrent machine works at every new address, with no changes
to the initial patch. The high and low outputs distinguish a data
pair from a separator even if the input bit is zero.
-/
namespace Rule30.Recurrent.Append

theorem send {x : Row} {g : Bool} (h : Ready x (Line.signal g))
    (d : Nat) (off : d%8=4) : Ready (frame x d) (Line.signal (!g)) := by
  have z : advance (Line.signal g) d = Line.signal (!g) := by
    cases g <;> apply Fin.ext <;> simp [Line.signal,phaseBit,advance] <;> omega
  rw [← z]
  exact h.after d

theorem cross (ps : List Dual.Command) (a b : Bool) {i : Nat} {w : Bool}
    (k : kind ps.length i = .add w) :
    stage ps a b (i+1) = frame (stage ps a b i)
      (gap (.add w) (.add (!w)) (epoch ps.length i)) := by
  rw [stage,epoch,frame_add,k,step k,stage]

def word (ps : List Dual.Command) (a b : Bool) := Dual.control a b ps ps.length

def carries (g w : Bool) := g ^^ w

theorem next_carries (g w : Bool) : carries g (!w) = !(carries g w) := by
  decide +revert +kernel

theorem ready (ps : List Dual.Command) (a b : Bool) (i : Nat) {w : Bool}
    (k : kind ps.length i = .add w) :
    Ready (stage ps a b i) (Line.signal (carries (word ps a b) w)) := by
  have ge : ps.length ≤ i := by
    rcases Nat.lt_or_ge i ps.length with u|u
    · rw [short u] at k; contradiction
    exact u
  induction ge generalizing w with
  | refl =>
    rw [first] at k
    have : w=false := by injection k with eq;exact eq.symm
    subst w
    rw [carries,Bool.xor_false]
    exact final_gate _ _ _
  | @step i ge ih =>
    change ps.length ≤ i at ge
    have prev : kind ps.length i = .add (!w) := by
      obtain ⟨j,rfl⟩ : ∃ j, i=ps.length+j := ⟨i-ps.length,by omega⟩
      have p := long ps.length j
      rw [step p] at k
      injection k with eq
      rwa [← eq,Bool.not_not]
    rw [cross _ _ _ prev]
    have result := send (ih prev) _ (after (!w) (epoch ps.length i))
    simpa only [Bool.not_not,next_carries] using result

theorem launch (ps : List Dual.Command) (a b : Bool) (i : Nat) {w : Bool}
    (k : kind ps.length i = .add w) :
    let z := stage ps a b i
    let g := gate z 0
    readout z w = (true,w) ∧
    readout (Ruler.frame z (13*rounds w+part w)) w = priorWrite w g ∧
    readout (Ruler.frame z (stop w)) w = result w g ∧
    gate (stage ps a b (i+1)) 0 = (result w g).1 := by
  have s := ready ps a b i k
  have t : Line.At (stage ps a b i) ground (Line.signal (carries (word ps a b) w)) :=
    ⟨s.base,s.data⟩
  have r := send s _ (after w (epoch ps.length i))
  have a' : Line.At _ ground _ := ⟨r.base,r.data⟩
  dsimp only
  rw [t.output.2,cross _ _ _ k,a'.output.2]
  exact ⟨preloads s _,first_visit s _,second_visit s _,rfl⟩

theorem appended (ps : List Dual.Command) (a b : Bool) (n i : Nat) {w : Bool}
    (le : i ≤ n) (k : kind ps.length i = .add w) :
    pair (panel ps a b n) ps.length i = result w (carries (word ps a b) w) := by
  have near (v : Bool) : -2000 ≤ slotAt (kind ps.length i) v := by
    have := slots (kind ps.length i) v
    omega
  rw [pair,address,address,restored _ _ _ _ _ le _ (near false),
    restored _ _ _ _ _ le _ (near true),k]
  exact second_visit (ready ps a b i k) _

theorem data (ps : List Dual.Command) (a b : Bool) (n j : Nat)
    (le : ps.length+2*j ≤ n) :
    pair (panel ps a b n) ps.length (ps.length+2*j) = (!(word ps a b),word ps a b) := by
  have k : kind ps.length (ps.length+2*j) = .add false := by
    rw [long,decide_eq_false (by omega)]
  rw [appended _ _ _ _ _ le k]
  simp [result,carries]

theorem separator (ps : List Dual.Command) (a b : Bool) (n j : Nat)
    (le : ps.length+2*j+1 ≤ n) :
    pair (panel ps a b n) ps.length (ps.length+2*j+1) = (word ps a b,word ps a b) := by
  have k : kind ps.length (ps.length+2*j) = .add false := by
    rw [long,decide_eq_false (by omega)]
  rw [appended _ _ _ _ _ le (step k)]
  simp [result,carries]

end Rule30.Recurrent.Append
