import Rule30.TagRelayHeadControl
import Rule30.TagRelayStockFixed

/-! Exact time of the terminal alarm on a common background, independent
of the number and contents of the older blocks. The ordinary short mark
also reports emptiness except for the zero decision register before
exhaustion of the old data. -/
namespace Rule30.TagRelay.Head
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Serial (finalDetector)
open Ivy.Fifo (Word)

variable {x : Row} {a b c : Bool} {ds : Word} {k n : Nat}

theorem nonempty (a b c : Bool) (ds : Word) (l : k<startOf ds) : source a b c ds k≠[] := by
  have e (r : Nat) : startOf ds≤(source a b c ds r).length+r := by
    induction r with
    | zero =>
      change startOf ds≤(seed a b c ds).length+0
      simp [seed,startOf];omega
    | succ r ih =>
      rw [source.step]
      generalize source a b c ds r=w at ih ⊢
      cases w with
      | nil => simp at ih;omega
      | cons d w =>
        rw [List.length_cons] at ih
        cases d <;> simp [Ivy.Fifo.takeOne] <;> omega
  intro z
  have v := e k
  rw [z,List.length_nil] at v
  omega

theorem empty (a b c : Bool) (h : older ds) (k : Nat) :
    source a b c ds k=[] ↔ live a b c=false ∧ startOf ds+lifetime a b c≤k := by
  by_cases l : k<startOf ds
  · exact ⟨fun v => False.elim (nonempty a b c ds l v),fun v => False.elim (by omega)⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [(accurate a b c h j).2,exhausted,Nat.add_le_add_iff_left]

theorem mem.zero (ds : Word) (a b c : Bool) (k : Nat) :
    mem ds (triple a b c) k=4 ↔
      (k<startOf ds ∧ triple a b c=4) ∨
      (live a b c=false ∧ startOf ds+lifetime a b c≤k) := by
  by_cases l : k<startOf ds
  · have e : mem ds (triple a b c) k=4 ↔ triple a b c=4 := by
      by_cases u : 3≤k
      · rw [held _ _ u (by omega)]
      have w : k=0 ∨ k=1 ∨ k=2 := by omega
      rcases w with rfl|rfl|rfl
      · rfl
      · rw [one];revert a b c;decide +kernel
      rw [two];revert a b c;decide +kernel
    simp [e,l,show ¬startOf ds+lifetime a b c≤k by omega]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [released,exhausted,Nat.add_le_add_iff_left]
  simp [l]

theorem mem.live (ds : Word) (h : live a b c=true) (k : Nat) : mem ds (triple a b c) k≠4 := by
  have d := (by decide : ∀x y z,Head.live x y z=true → triple x y z≠4) a b c h
  rw [ne_eq,zero]
  simp [d,h]

theorem mem.empty (ds : Word) (k : Nat) : mem ds 4 k=4 := by
  change mem ds (triple false false false) k=4
  rw [zero]
  change (k<startOf ds ∧ (4:Value)=4) ∨ (false=false ∧ startOf ds+0≤k)
  by_cases b : k<startOf ds
  · exact Or.inl ⟨b,rfl⟩
  exact Or.inr ⟨rfl,by omega⟩

theorem terminal (a b c : Bool) (h : older ds) (l : startOf ds+13≤n) :
    mem ds (triple a b c) n=4 ↔ Halts CTS.next CTS.halted (CTS.initial program (seed a b c ds)) := by
  have q := (by decide : ∀x y z,lifetime x y z≤13) a b c
  rw [mem.zero,halting a b c h]
  simp [show ¬n<startOf ds by omega,show startOf ds+lifetime a b c≤n by omega]

theorem Ready.spatial (g : Ready x a b c ds n) (h : older ds) (t : Nat) :
    detector.fires (run x t) ↔ ∃j,j≤n ∧ t=anchor j ∧
      ((j<startOf ds ∧ triple a b c=4) ∨ source a b c ds j=[]) := by
  rw [Stock.Ready.spatial g]
  apply exists_congr
  intro j
  rw [empty _ _ _ h,←mem.zero]
  rfl

theorem Ready.final (g : Ready x a b c ds n) (h : older ds) (l : startOf ds+13≤n) (t : Nat) :
    finalDetector.fires (run x t) ↔ t=anchor n ∧
      Halts CTS.next CTS.halted (CTS.initial program (seed a b c ds)) := by
  rw [Stock.Ready.finalSpatial g,←terminal a b c h l]
  rfl

theorem Ready.column (g : Ready x a b c ds n) (h : older ds) (l : startOf ds+13≤n) (t : Nat) :
    Stock.long (run x) t ↔ finalDetector.fires (run x t) := by
  rw [(Stock.Ready.history g).finalVertical,g.final h l,←terminal a b c h l]
  rfl

def turns (ds : Word) (r : Nat) := startOf ds+13+r
def encode (r : Nat) := Stock.install (fun w => script (w.drop 3))
  (fun w => turns (w.drop 3) r) Queue.input

theorem loaded (a b c : Bool) (ds : Word) (r : Nat) :
    Ready ((encode r).row (seed a b c ds)) a b c ds (turns ds r) :=
  Stock.loaded (fun w => script (w.drop 3)) (fun w => turns (w.drop 3) r)
    Queue.input (seed a b c ds)

theorem common (r : Nat) (a b c d e f : Bool) (ds : Word) (j : Int)
    (h : (encode r).row (seed a b c ds) j≠(encode r).row (seed d e f ds) j) :
    0≤j ∧ j<11 := by
  by_cases l : j<0
  · exact False.elim (h (((loaded a b c ds r).base _ l).trans ((loaded d e f ds r).base _ l).symm))
  refine ⟨by omega,?_⟩
  apply Decidable.byContradiction
  intro u
  have z (w : Word) : (encode r).row w j=false := by
    have d : (encode r).start w+↑((encode r).data w).length≤j := by
      rw [encode,Stock.install,Serial.plate,List.length_ofFn]
      change Serial.left (anchor (turns (w.drop 3) r))+↑(Serial.width (turns (w.drop 3) r))≤j
      unfold Serial.width Serial.left anchor period
      omega
    rw [Encoding.row,if_neg (by omega),dif_neg (by omega),show (encode r).right=Serial.east by rfl]
    simp [Period.read,Serial.east]
  exact h ((z _).trans (z _).symm)

theorem experiment (r : Nat) :
    let e := encode r
    e.left=Serial.west ∧ e.right=Serial.east ∧ ∀a b c ds,older ds →
      let x := e.row (seed a b c ds)
      let n := turns ds r
      (e.data (seed a b c ds)).length≤10817+709278*n ∧ Ready x a b c ds n ∧
      (∀k,k<n → Stock.pin x k=showHead (source a b c ds k) ∧
        source a b c ds (k+1)=Permit.issue (Ivy.Fifo.table program k) (source a b c ds k) (Stock.pin x k)) ∧
      (∀t,Stock.long (run x) t ↔ finalDetector.fires (run x t)) ∧
      (∀t,finalDetector.fires (run x t) ↔ t=anchor n ∧
        Halts CTS.next CTS.halted (CTS.initial program (seed a b c ds))) := by
  refine ⟨rfl,rfl,fun a b c ds h => ?_⟩
  have g := loaded a b c ds r
  have l : startOf ds+13≤turns ds r := Nat.le_add_right _ _
  exact ⟨Stock.size _ _ _ _,g,fun _ u => ⟨g.pin h u,g.issued h u⟩,g.column h l,g.final h l⟩

end Rule30.TagRelay.Head
