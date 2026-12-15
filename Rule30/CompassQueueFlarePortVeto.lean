import Rule30.CompassQueueFlarePortOuter

/-! A matched high pair on the inner entrance can occur only on
the first return, and only on three width-16 prefixes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
open Center (word_bit)
open Center.Reverse (word short)

private def exceptional (i : Nat) : List Nat := match i with
  | 0 => [899, 1411, 1923]
  | 1 => [196, 1220]
  | 2 => [366, 1390, 1902]
  | 3 => [290, 802, 1314, 1826]
  | 4 => [502, 1014, 1526, 2038]
  | 5 => [18, 530, 1042, 1554]
  | 6 => [63, 831, 1087, 1599, 1855]
  | 7 => [65, 449, 833, 1089, 1473, 1601]
  | 8 => [226, 354, 610, 994, 1122, 1250, 1378, 1634, 1762]
  | 9 => [54, 310, 566, 822, 950, 1078, 1334, 1718, 1846, 1974]
  | 10 => [82, 146, 466, 658, 850, 978, 1106, 1170, 1490, 1618, 1874, 2002]
  | 11 => [95, 223, 351, 511, 607, 767, 991, 1119, 1247, 1375, 1535, 1631, 1759, 1791, 2047]
  | _ => []

private def omitted (i : Nat) :=
  (exceptional i).foldl (fun z k => z ||| (1 <<< k)) 0

private def kept (i : Nat) := hold i ^^^ omitted i

set_option maxHeartbeats 4000000 in
private theorem check : ∀ i : Fin 11,
    Fixed 11 (52+39*↑i.val) (kept i.val) (kept (i.val+1)) ∧
    Fixed 11 (52+39*↑i.val) (omitted i.val) (omitted (i.val+1)) := by
  decide +kernel

abbrev exceptionalWord (v : Nat) := v=899 ∨ v=1411 ∨ v=1923
def Veto (x : Row) (a : Int) := exceptionalWord (word x (a+5) 11)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem classification : ∀ i : Fin 2048,
    ((hold 11).testBit i.val=true → ¬exceptionalWord i.val) ∧
    ((hold 0).testBit i.val=true → ¬exceptionalWord i.val → (kept 0).testBit i.val=true) ∧
    (exceptionalWord i.val → (omitted 0).testBit i.val=true) ∧
    ((kept 11).testBit i.val=true → i.val.testBit 2=false) ∧
    ((omitted 11).testBit i.val=true → i.val.testBit 2=true) := by
  decide +kernel

variable {x : Row} {a : Int} {j : Nat}

theorem Waiting.cleared (h : Waiting x a) : ¬Veto (run x 11) a :=
  (classification ⟨word (run x 11) (a+5) 11,short ..⟩).1 (h.mid 11 (by decide)).2

private theorem advance (h : Waiting x a) (s : Nat → Nat)
    (g : (s 0).testBit (word x (a+5) 11)=true)
    (z : ∀ i : Fin 11, Fixed 11 (52+39*↑i.val) (s i.val) (s (i.val+1))) :
    (s 11).testBit (word (run x 11) (a+5) 11)=true := by
  have u (t : Nat) (ht : t≤11) : Band (run x t) (a+5) (52+39*↑t) 11 (s t) := by
    induction t with
    | zero => exact ⟨h.1,g⟩
    | succ t ih =>
      have v := (ih (by omega)).next (fixed (by decide) (z ⟨t,by omega⟩))
      rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
        show (52:Int)+39*↑t+39=52+39*↑(t+1:Nat) by omega] at v
      exact v
  exact (u 11 (by decide)).2

theorem Waiting.veto (h : Waiting x a) : run x 11 (a+7)=true ↔ Veto x a := by
  have s := (classification ⟨word x (a+5) 11,short ..⟩).2
  have v := (classification ⟨word (run x 11) (a+5) 11,short ..⟩).2.2.2
  dsimp only at s v
  rw [show a+7=a+5+↑(2:Nat) by omega,←word_bit (run x 11) (a+5) (show 2<11 by decide)]
  constructor
  · intro b
    apply Classical.byContradiction
    intro g
    have e := v.1 (advance h kept (s.1 h.2 g) (fun i => (check i).1))
    rw [e] at b
    contradiction
  exact fun g => v.2 (advance h omitted (s.2.1 g) (fun i => (check i).2))

theorem resting (h : Rest x a) (e : ∀ k≤j,¬request x a k) :
    Waiting (run x (11*j)) a := by
  rcases before (j:=j) h.ready (fun i hi => e i (by omega)) with g|g
  · exact g
  exact False.elim (e _ (by omega) g.pair)

theorem once (h : Rest x a) (e : ∀ k≤j,¬request x a k) :
    run x (11*(j+1)) (a+7)=true ↔ j=0 ∧ Veto x a := by
  rw [Nat.mul_succ,run_add,(resting h e).veto]
  cases j with
  | zero => exact ⟨fun v => ⟨rfl,v⟩,fun v => v.2⟩
  | succ j =>
    rw [Nat.mul_succ,run_add]
    exact iff_of_false ((resting (j:=j) h (fun k hk => e _ (by omega))).cleared)
      (fun v => by have g := v.1;omega)

theorem normal (g : x (a+10)=true) : ¬Veto x a := by
  intro e
  rw [show a+10=a+5+↑(5:Nat) by omega,←word_bit x (a+5) (show 5<11 by decide)] at g
  rcases e with v|v|v <;> rw [v] at g <;> contradiction

theorem single (h : Rest x a) (e : ∀ k≤j,¬request x a k)
    (f : j≠0 ∨ ¬Veto x a) :
    request x a (j+1) ↔ run x (11*(j+1)) (a+8)=true := by
  have z : run x (11*(j+1)) (a+7)=false := by
    rw [←Bool.not_eq_true,once h e]
    rintro ⟨v,w⟩
    exact f.elim (fun u => u v) (fun u => u w)
  rw [request,z]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
