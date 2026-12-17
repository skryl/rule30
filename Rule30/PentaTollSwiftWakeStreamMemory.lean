import Rule30.PentaTollSwiftWakeStreamPair
import Rule30.Simulation

/-!
Literal finite input with blank tails. The first n raw slots at
each station have the full capacity of the n initial cells. Two
streams agree through any slot exactly when their corresponding
initial cells agree. Thus the current stream always determines its
successor and predecessor. The first difference travels forever.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
set_option Elab.async false
set_option maxHeartbeats 1800000

def row (w : List Bool) : Row := fun i =>
  if i≤0 then w[(-i).toNat]?.getD false else decide (i=3)

def machine : Encoding where
  left := ⟨[false],by decide⟩
  right := ⟨[false],by decide⟩
  start w := -↑w.length
  data w := List.ofFn (fun i : Fin (w.length+4) => row w (-↑w.length+↑i.val))

theorem finite (w : List Bool) (i : Int) (a : i≤ -↑w.length ∨ i>3) :
    row w i=false := by
  rw [row]
  split
  · rw [List.getElem?_eq_none (by omega)]
    rfl
  simp [show i≠3 by omega]

theorem built (w : List Bool) : machine.row w=row w := by
  funext i
  rw [Encoding.row]
  simp only [machine,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rw [finite w i (by omega)]
    simp [Period.read]
  split
  · rw [show -↑w.length+(↑(i- -↑w.length).toNat:Int)=i by omega]
  rw [finite w i (by omega)]
  simp [Period.read]

theorem literal (w : List Bool) (i : Nat) :
    machine.row w (-↑i)=w[i]?.getD false := by
  rw [built,row,if_pos (by omega),Int.neg_neg,Int.toNat_ofNat]

theorem mark (w : List Bool) : Mark (row w) :=
  ⟨rfl,rfl,rfl,fun i e => finite w i (.inr e)⟩

variable {x y : Row} {k : Nat}

theorem strict (a : Mark x) (b : Mark y) (i : Int) (v : i>0) : x i=y i := by
  by_cases c : i=1
  · rw [c,a.1,b.1]
  by_cases d : i=2
  · rw [d,a.2.1,b.2.1]
  by_cases e : i=3
  · rw [e,a.2.2.1,b.2.2.1]
  rw [a.2.2.2 i (by omega),b.2.2.2 i (by omega)]

theorem different (g : Rightmost x y (-↑k)) (j : Nat) :
    read x j k≠read y j k := by
  have e := (g.after (j+k)).1
  rw [show -(↑k:Int)+↑(j+k:Nat)=↑j by omega] at e
  exact e

theorem equal (j : Nat) (g : ∀ i≥ -↑k,x i=y i) :
    read x j k=read y j k := light_cone (fun i a _ => g _ (by omega))

theorem agreement (a : Mark x) (b : Mark y) (j n : Nat) :
    (∀ k,k<n → read x j k=read y j k) ↔ ∀ i> -↑n,x i=y i := by
  refine ⟨?_,fun v k l => equal j (fun i p => v i (by omega))⟩
  induction n with
  | zero =>
    intro _ i l
    exact strict a b _ (by omega)
  | succ n ih =>
    intro e i l
    have g := ih (fun k u => e k (by omega))
    by_cases u : i= -↑n
    · rw [u]
      apply Classical.byContradiction
      intro ne
      exact different (k:=n) ⟨ne,g⟩ j (e n (by omega))
    exact g _ (by omega)

theorem retained (a : Mark x) (b : Mark y) (n i j : Nat) :
    (∀ k,k<n → read x i k=read y i k) ↔ (∀ k,k<n → read x j k=read y j k) :=
  (agreement a b i n).trans (agreement a b j n).symm

/-- A comparison with only the transmitted site reversed at one
date. In particular no distant western cells need to be changed. -/
theorem sensitive (x : Row) (j k d : Nat) :
    run (flip (run x (j+k)) j) d (↑j+↑d)≠read x (j+d) k := by
  have a := single (run x (j+k)) (↑j)
  have r : Rightmost (flip (run x (j+k)) j) (run x (j+k)) j :=
    ⟨a.1,fun i l => a.2 i (by omega)⟩
  rw [read,show j+d+k=j+k+d by omega,run_add x (j+k) d,Int.natCast_add]
  exact (r.after d).1

private theorem initial (w : List Bool) (c : Bool) (i : Int) (a : i> -↑w.length) :
    row (w++[c]) i=row w i := by
  rw [row,row]
  split
  · rw [List.getElem?_append_left (by omega)]
  rfl

private theorem choice (w : List Bool) (j : Nat) :
    read (row (w++[false])) j w.length≠read (row (w++[true])) j w.length := by
  apply different
  constructor
  · rw [row,row,if_pos (by omega),if_pos (by omega),Int.neg_neg,Int.toNat_ofNat,
      List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),Nat.sub_self]
    decide
  intro i l
  exact (initial w false i l).trans (initial w true i l).symm

theorem capacity (j n : Nat) (f : Nat → Bool) :
    ∃ w : List Bool,w.length=n ∧ ∀ k,k<n → read (row w) j k=f k := by
  induction n with
  | zero => exact ⟨[],rfl,fun _ l => by omega⟩
  | succ n ih =>
    obtain ⟨w,g,b⟩ := ih
    have v : ∃ c,read (row (w++[c])) j n=f n := by
      by_cases e : read (row (w++[false])) j n=f n
      · exact ⟨false,e⟩
      have p := choice w j
      rw [g] at p
      exact ⟨true,(show ∀ a b d : Bool,a≠b → a≠d → b=d by decide) _ _ _ p e⟩
    obtain ⟨c,u⟩ := v
    refine ⟨w++[c],by simp [g],fun k e => ?_⟩
    by_cases l : k=n
    · rw [l];exact u
    exact (equal (x:=row (w++[c])) (y:=row w) (k:=k) j
      (fun i a => initial w c i (by omega))).trans (b k (by omega))

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
