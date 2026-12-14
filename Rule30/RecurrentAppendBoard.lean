import Rule30.RecurrentAppendTime

/-!
Checkpoints are at the completed second writes. Every later checkpoint
has the same two outputs on all prior pairs. Restoration includes a
whole piece of the surrounding row and a fresh pair farther to the
left. The starting row does not depend on how long we run.
-/
namespace Rule30.Recurrent.Append

def seed (ps : List Dual.Command) := Dual.input (delays ps.length) ps
def base (ps : List Dual.Command) := Dual.origin (delays ps.length) ps

def stage (ps : List Dual.Command) (a b : Bool) (i : Nat) :=
  frame (base ps a b) (epoch ps.length i)

def panel (ps : List Dual.Command) (a b : Bool) (n : Nat) :=
  Ruler.frame (base ps a b) (stamp ps.length n)

def address (m i : Nat) (v : Bool) := slotAt (kind m i) v - 19*(epoch m i:Int)
def pair (x : Row) (m i : Nat) := (x (address m i false),x (address m i true))

theorem physical (ps : List Dual.Command) (a b : Bool) (n : Nat) (z : Int) :
    panel ps a b n z =
      run (seed ps a b) (416+stamp ps.length n) (z-192+↑(stamp ps.length n)) := by
  unfold panel base Dual.origin Ruler.frame frame seed
  rw [translate,← run_add]
  congr 1
  omega

theorem separated (m : Nat) {i j : Nat} (lt : i < j) (v w : Bool) :
    address m j w + 800 < address m i v := by
  have a := growth m i
  have u : epoch m (i+1) ≤ epoch m j := distance m lt
  have l := slots (kind m i) v
  have r := slots (kind m j) w
  unfold address
  omega

theorem fixed {x : Row} (h : Line.Blank x) (k n : Nat) (z : Int)
    (lo : -2000-38*(k:Int) ≤ z) :
    Ruler.frame x (n*period k) z = x z := by
  have jump (j : Nat) :
      Ruler.frame x (j+period k) z = Ruler.frame x j z := by
    have q := Cascade.prefix_period x 863 (fun i hi => h i (by omega))
      (12*depth k) j (863-z) (by unfold depth;omega)
    unfold Cascade.frame at q
    unfold Ruler.frame period
    rwa [show 863+↑(j+2^(12*depth k))-(863-z) = z+↑(j+2^(12*depth k)) by omega,
      show 863+(j:Int)-(863-z)=z+j by omega] at q
  induction n with
  | zero => rw [Nat.zero_mul,Ruler.origin]
  | succ n ih => rw [Nat.succ_mul,jump,ih]

variable (ps : List Dual.Command) (a b : Bool) (n i : Nat)

theorem next : panel ps a b (n+1) =
    Ruler.frame (panel ps a b n)
      (mult (kind ps.length n) (kind ps.length (n+1)) * period (epoch ps.length n)) := by
  rw [panel,skip_mark,Ruler.add,panel]

theorem blank : Line.Blank (panel ps a b n) := (Dual.blank _ _ _ _).future _

theorem restored (le : i ≤ n) (z : Int) (lo : -2000 ≤ z) :
    panel ps a b n (z-19*(epoch ps.length i:Int)) =
      Ruler.frame (stage ps a b i) (time (kind ps.length i)) z := by
  induction le with
  | refl => rw [panel,stamp,frame_right,stage]
  | @step n h ih =>
    have d := distance ps.length h
    rw [next,fixed (blank _ _ _ _) _ _ _ (by omega),ih]

theorem retained (le : i ≤ n) : pair (panel ps a b (n+1)) ps.length i =
    pair (panel ps a b n) ps.length i := by
  have near (v : Bool) : -2000 ≤ slotAt (kind ps.length i) v := by
    have := slots (kind ps.length i) v; omega
  unfold pair address
  rw [restored _ _ _ _ _ (by omega) _ (near false),
    restored _ _ _ _ _ (by omega) _ (near true),
    restored _ _ _ _ _ le _ (near false),restored _ _ _ _ _ le _ (near true)]

theorem earlier (le : i ≤ ps.length) :
    stage ps a b i = Dual.visit (delays ps.length) ps a b i := by
  rw [stage,Dual.visit,count le]
  rfl

theorem contents {p : Dual.Command} (le : i ≤ n) (actual : ps[i]? = some p) :
    pair (panel ps a b n) ps.length i = Dual.write2 p (Dual.control a b ps i) := by
  have lt : i < ps.length := by
    rcases Nat.lt_or_ge i ps.length with h|h
    · exact h
    rw [List.getElem?_eq_none h] at actual
    contradiction
  have q := (Dual.passes (delays ps.length) ps a b i actual).2.2.1
  rw [Dual.output] at q
  rw [pair,address,address,short lt]
  change (panel _ _ _ _ (-9-19*(epoch ps.length i:Int)),
      panel _ _ _ _ (-5-19*(epoch ps.length i:Int))) = _
  rw [restored _ _ _ _ _ le _ (by decide),restored _ _ _ _ _ le _ (by decide),
    short lt,earlier _ _ _ _ (by omega)]
  exact q

theorem final_gate :
    Ready (stage ps a b ps.length) (Line.signal (Dual.control a b ps ps.length)) := by
  rw [earlier _ _ _ _ (Nat.le_refl _)]
  have r := Dual.active (delays ps.length) ps a b ps.length
  rw [Dual.Active,List.drop_length,Dual.compile] at r
  exact r.ready

end Rule30.Recurrent.Append
