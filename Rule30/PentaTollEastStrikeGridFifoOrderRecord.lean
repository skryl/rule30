import Rule30.PentaTollEastStrikeGridFifoOrderMark

/-! The finite strip from site 7 to the right edge determines all of
the original symbols that have fully passed the packet. The raw age can
be read from the rightmost one. This decoder has no input-length hint. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order.Record
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 700

def Strip (x y : Row) (t : Nat) := ∀i : Int,7≤i → i≤8+t → x i=y i

def collect : Option (Bool × Bool) → Word → Word
  | none,_ => []
  | some (b,a),v => b::if a then [] else v

def scan (x : Row) (t : Nat) : Nat → Nat → Word
  | _,0 => []
  | j,n+1 => collect (sample (Ledger.old x t (524288*j))) (scan x t (j+1) n)

theorem step (x : Row) (t j n : Nat) : scan x t j (n+1)=
    collect (sample (Ledger.old x t (524288*j))) (scan x t (j+1) n) := rfl

def input (x : Row) (t : Nat) := scan x t 0 (t/524288)

variable {x : Row} {w v : Word} {j k n s t : Nat}

theorem edge (w : Word) : Ledger.Edge (encoding.row w) := east w

theorem clock (w : Word) (t : Nat) (i : Int) (b : 8+(t:Int)≤i) :
    run (encoding.row w) t i=decide (i=8+t) := Ledger.moves (edge w) t i b

theorem old (h : Strip x (run (encoding.row w) t) t) (l : j<t/524288) :
    sample (Ledger.old x t (524288*j))=sample (run (encoding.row w) (524288*j)) := by
  apply support
  intro i a b
  refine Eq.trans ?_ (Ledger.earlier (edge w) (t:=t) (by omega) _ (by omega))
  apply Ledger.width (by omega) _ (by omega)
  exact fun z lo hi => h z (by omega) hi

theorem walkInput (h : Strip x (run (encoding.row w) t) t) (l : j<w.length)
    (r : j+n≤t/524288) : scan x t j n=(w.drop j).take n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [step,old h (by omega),original l,List.drop_eq_getElem_cons l,List.take_succ_cons]
    by_cases z : w.length=j+1
    · rw [List.drop_eq_nil_of_le (show w.length≤j+1 by omega),List.take_nil,
        decide_eq_true z]
      rfl
    rw [decide_eq_false z]
    exact congrArg (List.cons w[j]) (ih (by omega) (by omega))

theorem read (h : Strip x (run (encoding.row w) t) t) : input x t=w.take (t/524288) := by
  by_cases u : 0<w.length
  · rw [input,walkInput h u (by omega),List.drop_zero]
  have g : w=[] := List.eq_nil_of_length_eq_zero (by omega)
  subst w
  rw [input,List.take_nil]
  cases e : t/524288 with
  | zero => rfl
  | succ n =>
    rw [step,old h (by omega : 0<t/524288),Nat.mul_zero,run,empty,collect]

theorem retained (l : 524288*w.length≤t) (h : Strip x (run (encoding.row w) t) t) :
    input x t=w := by rw [read h,List.take_of_length_le (by omega)]

theorem distinct (a : 524288*w.length≤t) (b : 524288*v.length≤t) (e : w≠v) :
    ¬Strip (run (encoding.row w) t) (run (encoding.row v) t) t := by
  intro h
  exact e ((retained a (fun _ _ _ => rfl)).symm.trans (retained b h))

theorem unique (a : 524288*w.length≤t) (b : 524288*v.length≤s)
    (h : run (encoding.row w) t=run (encoding.row v) s) : w=v ∧ t=s := by
  have z := Ledger.age (edge w) (edge v) h
  subst s
  exact ⟨(retained a (fun _ _ _ => rfl)).symm.trans (retained b (fun i _ _ => congrFun h i)),rfl⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order.Record
