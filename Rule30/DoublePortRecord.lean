import Rule30.DoublePortAlign
import Rule30.CompassBellPortRead

/-!
A finite permanent record under any controller returning every
4096 ticks. Storage follows the generic period test from Lane.
This file shows that the live carry reader still works below and
through the record, without knowing its contents.
-/
namespace Rule30.Double.Depth
open Ruler (frame)
open Transit.Stride (Repeat)
open Rotor.Front.Pair.Compass.Bell.Port (Lane)

private structure Clear (c : Lane) : Prop where
  ready : c.Ready
  divides : ∀ t : Nat, 4096 ∣ t → Repeat c.x t c.a → c.p ∣ t
  dark : ∀ t : Nat, 4096 ∣ t → ∀ i : Int, i<0 → Rightmost (frame c.x t) c.x i → c.x i=false

variable {c : Lane}

private theorem Clear.drop (h : Clear c) (g : c.grows=true) : Clear c.drop := by
  refine ⟨h.ready.drop,?_,h.dark⟩
  intro t u r
  change Repeat c.x t (c.a-1) at r
  have z := h.ready.2.2 (c.a-1) (by omega)
  exact Lane.even_pass h.ready.1 g z (h.divides t u (r.shrink (by omega)))
    ((r _ (Int.le_refl _)).trans z)

private theorem Clear.slot (h : Clear c) : Clear c.slot := by
  rw [Lane.slot]
  split
  · rename_i g
    split
    · exact (h.drop g).drop ‹_›
    · exact h.drop g
  exact h

private theorem Clear.put (h : Clear c) (b : Bool) : Clear (c.put b) := by
  have r := h.ready.put b
  have a : (c.put b).a=c.slot.a-1 := rfl
  have pre (i : Int) (hi : i≥c.slot.a) : (c.put b).x i=c.slot.x i :=
    (c.put_keeps b i hi).trans (congrFun (Lane.slot_row c).symm i)
  have d (t : Nat) (u : 4096 ∣ t) (v : Repeat (c.put b).x t c.slot.a) :
      (c.put b).p ∣ t := h.slot.divides t u (Lane.repeat_under v pre)
  refine ⟨r,fun t u v => d t u (v.shrink (by omega)),?_⟩
  intro t u i lo g
  by_cases e : c.slot.a≤i
  · rw [pre i e]
    apply h.slot.dark t u i lo
    refine ⟨?_,?_⟩
    · rw [← Ruler.same pre t i e,← pre i e]
      exact g.1
    intro j l
    rw [← Ruler.same pre t j (by omega),← pre j (by omega)]
    exact g.2 _ l
  by_cases f : i<(c.put b).a
  · exact r.2.2 i f
  obtain ⟨k,rfl⟩ := d t u (fun j hi => g.2 _ (by omega))
  exact False.elim (g.1 (r.1.multiple k i (by omega)))

private theorem Clear.write (h : Clear c) (bits : List Bool) : Clear (c.write bits) := by
  induction bits generalizing c with
  | nil => exact h
  | cons b bits ih => exact ih (h.put b)

def record (c : Lane) (bits : List Bool) := (c.write bits).put true

def budget (n : Nat) := 3*(n+1)

theorem recorded (c : Lane) (bits : List Bool) (i : Int) (hi : i≥c.a) :
    (record c bits).x i=c.x i := by
  have := (c.write_range bits).2
  rw [record,Lane.put_above _ _ _ (by omega),Lane.write_above _ _ _ hi]

theorem meter (h : c.Ready) (a : c.a=0) (p : c.p=4096)
    (bits : List Bool) {n : Nat} (enough : bits.length≤n) :
    Meter (record c bits).x (budget n) := by
  have zero : Clear c :=
    ⟨h,by rw [p]; exact fun _ u _ => u,fun _ _ i lo _ => h.2.2 _ (by omega)⟩
  have z := (zero.write bits).put true
  have ret (t : Nat) (d : 4096 ∣ t) : Repeat (record c bits).x t c.a := by
    obtain ⟨k,rfl⟩ := d
    rw [← p]
    exact (Lane.repeat_under h.1 (fun i u => (recorded c bits i u).symm)).multiple k
  refine ⟨?_,fun t d i hi => ret t d i (by omega),?_⟩
  · refine ⟨(record c bits).a,?_,(c.write bits).put_bit true,z.ready.2.2⟩
    have l := c.write_range bits
    have r := (c.write bits).put_range true
    unfold record budget
    omega
  intro t d i g
  apply z.dark t d i _ g
  apply Int.lt_of_not_ge
  exact fun u => g.1 (ret t d _ (by omega))

private theorem blank (h : c.Ready) : (c.put false).x=c.x := by
  funext i
  have a := (Lane.slot_range c).2
  rw [Lane.put,Lane.store]
  dsimp only
  rw [Lane.slot_row]
  split
  · exact (h.2.2 i (by omega)).symm
  rfl

private theorem pad (h : c.Ready) (k : Nat) :
    (c.write (List.replicate k false)).x=c.x := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,Lane.write,ih (h.put false),blank h]

def trim (w : List Bool) := (((w.reverse.dropWhile (!·)).drop 1).reverse)

private theorem trimmed (w : List Bool) (k : Nat) :
    trim (w++[true]++List.replicate k false)=w := by
  induction k with
  | zero => simp [trim]
  | succ k ih =>
    rw [trim,List.reverse_append,List.reverse_replicate,List.replicate_succ,
      List.cons_append,List.dropWhile_cons_of_pos (by decide)]
    simpa only [trim,List.reverse_append,List.reverse_replicate] using ih

/-- Start at the first controller ray, after alignment. The sentinel
distinguishes short records from trailing zeros. -/
def scan (x : Row) (n : Nat) := trim ((Lane.mk 0 4096 x).read (n+1))

private theorem read_length (c : Lane) (n : Nat) : (c.read n).length=n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [Lane.read,List.length_cons,ih]

theorem scan_record (h : c.Ready) (a : c.a=0) (p : c.p=4096)
    (bits : List Bool) {n t : Nat} (enough : bits.length≤n) (divi : 4096 ∣ t) :
    scan (frame (record c bits).x t) n=bits := by
  let v := bits++[true]++List.replicate (n-bits.length) false
  have len : v.length=n+1 := by simp [v];omega
  have e : (c.write v).x=(record c bits).x := by
    unfold v
    rw [Lane.write_append,pad (h.write _),Lane.write_append]
    rfl
  have u : c.p ∣ t := by rwa [p]
  obtain ⟨tail,q⟩ := Lane.recovered h v (y:=(record c bits).x)
    (fun i _ => congrFun e.symm i) u (n:=n+1) (by omega)
  have z := congrArg List.length q
  rw [read_length,List.length_append,len] at z
  rw [Lane.view,a,p,show tail=[] from List.eq_nil_of_length_eq_zero (by omega),
    List.append_nil] at q
  rw [scan,q]
  exact trimmed _ _

end Rule30.Double.Depth
