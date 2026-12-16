import Rule30.PentaTollEastStrikeGridFifoOrderSize
import Rule30.PentaTollEastStrikeGridFifoInspect

/-! A finite test identifies the final input symbol before the generated
symbols. Its western instruction can condition the next head on the saved
bit. Earlier instructions can only deliver a literal. Both evaluations
below are part of a static decoder. Neither edits the installed orbit. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order.Record
open Routing.Op (LeftEq)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 1850000
set_option maxRecDepth 700

def result (x : Row) (b : Bool) := run (Spool.plant (Stem.packet false b) x) 524288 7

def sample (x : Row) : Option (Bool × Bool) :=
  if Inspect.mark x then none else some (x 7,result x false ^^ result x true)

def final : Option Bool → Face
  | none => .optional true
  | some b => .literal b

variable {x y : Row} {w : Word} {k t : Nat} {m : Mode} {f : Face}

theorem support (h : ∀i : Int,-524281≤i → i≤7 → x i=y i) : sample x=sample y := by
  have z (b : Bool) : result x b=result y b := by
    apply light_cone
    intro j l _
    by_cases a : j<0
    · rw [Spool.plant,Spool.plant,if_pos a,if_pos a,h j (by omega) (by omega)]
    rw [Spool.plant,Spool.plant,if_neg a,if_neg a]
  rw [sample,sample,Inspect.localMark (x:=x) (y:=y) (fun j a b => h j (by omega) (by omega)),
    h 7 (by decide) (by decide),z,z]

theorem probe (b : Bool) (h : LeftEq x y) :
    Held (Spool.plant (Stem.packet false b) x) y (Stem.packet false b) := by
  constructor
  · intro i l
    rw [Spool.plant,if_pos l,h _ l]
  intro i l
  simp only [Spool.plant,Int.zero_add,if_neg (by omega : ¬(i:Int)<0),
    if_pos (by omega : (i:Int)<8),Int.toNat_ofNat]

theorem route (h : LeftEq x (pass m (some f) y)) (b : Bool) :
    result x b=f.value (update m b false) := by
  have a := (deliver m (some f) false b (y:=y) (probe b h)).next
  exact (Stem.sample a 7 (by decide)).trans (Stem.observe _ _).1

theorem symbol {o : Option Bool} (h : LeftEq x (pass m (some (final o)) y))
    (e : m≠.clear) : sample x=some (x 7,o.isNone) := by
  have d : Inspect.mark x=false :=
    (deliver m (some (final o)) false true (y:=y) (Inspect.probe h)).contact
  rw [sample,d,if_neg (by decide),route h,route h]
  cases m with
  | clear => exact False.elim (e rfl)
  | hold | save => rcases o with _|(_|_) <;> rfl

theorem shape (v : Word) (r : Script) (b q : Bool) (m : Mode) (e : m≠.clear)
    (k : Nat) (l : k<(b::v).length) :
    let s := ⟨.literal b,m⟩::(fixed .hold v ++ ⟨.optional true,.hold⟩::r)
    ∃d,d≠Mode.clear ∧ plan s k=some (d,some (final (b::v)[k+1]?)) ∧
      ∃p,state q s k=Stem.packet (b::v)[k] p := by
  induction k generalizing b q m v with
  | zero =>
    refine ⟨m,e,?_,q,rfl⟩
    cases v <;> rfl
  | succ k ih =>
    cases v with
    | nil => simp at l
    | cons a v =>
      exact ih v a (update m q b) .hold (by decide) (by simpa using l)

theorem initial (w : Word) (l : k<w.length) :
    ∃d,d≠Mode.clear ∧ plan (compile w) k=some (d,some (final w[k+1]?)) ∧
      ∃p,state false (compile w) k=Stem.packet w[k] p := by
  cases w with
  | nil => simp at l
  | cons b v =>
    let a := turn true v
    let f := out true v
    let c := turn a f
    let g := out a f
    let r := gated [false,true,false] ++ fixed .hold f ++ middlePass a ++ lastPass a c g
    have z : compile (b::v)=⟨.literal b,.save⟩::(fixed .hold v ++ ⟨.optional true,.hold⟩::r) := by
      simp [compile,frontPass,r,a,c,g,f,gated,U]
    rw [z]
    exact shape v r b false .save (by decide) k l

theorem extent (w : Word) : w.length≤(compile w).length := by
  cases w with
  | nil => exact Nat.le_refl _
  | cons b v =>
    simp only [compile,frontPass,List.length_append,fixed,List.length_map,List.length_cons,
      List.length_nil]
    omega

theorem stock (w : Word) (h : k<(job (compile w)).size) :
    LeftEq ((job (compile w)).slot k) (load (plan (compile w) k) ((job (compile w)).stock (k+1))) := by
  have a := ((valid (compile w)).runs (Nat.le_of_lt h)).base
  rw [Spool.Job.stock,show (job (compile w)).size-k=(job (compile w)).size-(k+1)+1 by omega,
    Spool.roll] at a
  exact a

theorem original (l : k<w.length) :
    sample (run (encoding.row w) (524288*k))=some (w[k],decide (w.length=k+1)) := by
  have h := Nat.lt_trans (Nat.lt_of_lt_of_le l (extent w)) (bound (compile w)).1
  obtain ⟨d,e,p,q,z⟩ := initial w l
  have u := stock w h
  rw [p,load] at u
  have v : Held ((job (compile w)).slot k) ((job (compile w)).stock k)
      (state false (compile w) k) := (valid (compile w)).runs (Nat.le_of_lt h)
  rw [z] at v
  have a : (job (compile w)).slot k 7=w[k] :=
    (Stem.sample v 7 (by decide)).trans (Stem.observe _ _).1
  rw [built]
  change sample ((job (compile w)).slot k)=_
  rw [symbol u e,a]
  by_cases r : k+1<w.length
  · rw [List.getElem?_eq_getElem r,decide_eq_false (by omega : w.length≠k+1)]
    rfl
  rw [List.getElem?_eq_none (by omega),decide_eq_true (by omega : w.length=k+1)]
  rfl

theorem empty : sample (encoding.row [])=none := by
  have a := stock [] (k:=0) (bound (compile [])).1
  have u : Inspect.mark ((job (compile [])).slot 0)=true :=
    (Stem.terminal 2 (y:=(job (compile [])).stock 1) (Inspect.probe a)).contact
  rw [built,sample]
  exact if_pos u

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order.Record
