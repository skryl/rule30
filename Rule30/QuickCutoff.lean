import Rule30.QuickCapture
import Rule30.Stream

/-!
A finite left patch leaves every cell from site −6 rightward
unchanged through an arbitrary cutoff. The bit at −5 then becomes
permanently high. A phase-zero marker forces that bit low on the
following tick, so no later marker can occur.
-/
namespace Rule30.Quick.Return.Cutoff

variable {x : Nat}

theorem stock (h : Safe x) (t : Nat) (i : Int) (hi : i≤0) :
    run (start x) t i=wall (4+t) (-i).toNat := by
  by_cases low : t≤4
  · rw [h.run_half low,left _ _ hi]
  obtain ⟨n,d,u,rfl⟩ : ∃ n d : Nat,d<8 ∧ t=4+(8*n+d) :=
    ⟨(t-4)/8,(t-4)%8,by omega,by omega⟩
  rw [run_add,h.entry.1,h.2.phase _ _ (by omega),left _ _ hi,wall,wall,
    show (4+(4+(8*n+d)))%8=d%8 by omega]

theorem cycle (h : Safe x) (n : Nat) :
    run (start x) (4+8*n)=row (word (resume x) n) := by
  rw [run_add,h.entry.1,h.2.round]

def ticks (limit : Nat) :=
  List.ofFn fun i : Fin (limit+2) => wall (4+i.val) 5

def controller (limit : Nat) : Row := fun i =>
  Stream.prescribe (ticks limit) (fun j => start 0 (j-5)) (i+5)

def capped (limit x : Nat) : Row := fun i =>
  if i≤ -5 then controller limit i else start x i

theorem width (limit : Nat) : (ticks limit).length=limit+2 := by
  simp only [ticks,List.length_ofFn]

theorem outside (limit x : Nat) (i : Int) (hi : i≤ -5-4*((limit:Int)+2)) :
    capped limit x i=decide ((i+5)%2=0) := by
  rw [capped,if_pos (by omega),controller,
    Stream.prescribe_left _ _ _ (by rw [width];omega)]

theorem data (limit x : Nat) (i : Int) (hi : -5<i) :
    capped limit x i=start x i := if_neg (by omega)

private theorem right (limit : Nat) (i : Int) (hi : -5<i) :
    controller limit i=start 0 i := by
  rw [controller,Stream.prescribe_right _ _ _ (by omega),Int.add_sub_cancel]

private theorem offset (y : Row) (t : Nat) (i : Int) :
    run (fun j => y (j+5)) t i=run y t (i+5) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,show i-1+5=i+5-1 by omega,show i+1+5=i+5+1 by omega]

theorem clock (limit t : Nat) : run (controller limit) t (-5)=
    if t≤limit+1 then wall (4+t) 5 else true := by
  unfold controller
  rw [offset,show (-5:Int)+5=0 by decide,Stream.prescribe_trace]
  split
  · rw [List.getElem?_eq_getElem (by rw [width];omega)]
    simp only [ticks,List.getElem_ofFn,Option.getD_some]
  rw [List.getElem?_eq_none (by rw [width];omega)]
  rfl

private theorem advance {y z : Row} {t : Nat} (e : ∀ i : Int, -5<i → run y t i=run z t i)
    (a : run y t (-5)=run z t (-5)) : ∀ i : Int, -5<i → run y (t+1) i=run z (t+1) i := by
  intro i hi
  have q : run y t (i-1)=run z t (i-1) := by
    by_cases p : i-1= -5
    · rw [p,a]
    exact e _ (by omega)
  rw [run,run,step,step,q,e _ hi,e _ (by omega)]

private theorem normal (limit t : Nat) (ht : t≤limit+1) :
    ∀ i : Int, -5<i → run (controller limit) t i=run (start 0) t i := by
  induction t with
  | zero => exact right limit
  | succ t ih =>
    apply advance (ih (by omega))
    rw [clock,if_pos (by omega),stock (show Safe 0 by decide) _ _ (by decide)]
    rfl

private theorem joined (h : Safe x) (limit t : Nat) :
    (∀ i≤(-5:Int), run (capped limit x) t i=run (controller limit) t i) ∧
    (t≤limit+1 → ∀ i : Int, -5<i → run (capped limit x) t i=run (start x) t i) := by
  induction t with
  | zero => exact ⟨fun _ hi => if_pos hi,fun _ => data limit x⟩
  | succ t ih =>
    constructor
    · intro i hi
      rw [run,run,step,step,ih.1 _ (by omega),ih.1 _ hi]
      by_cases low : i< -5
      · rw [ih.1 _ (by omega)]
      rw [show i= -5 by omega]
      by_cases ht : t≤limit+1
      · rw [ih.2 ht _ (by omega),normal limit t ht (-5+1) (by omega),
          stock h _ _ (by omega),stock (show Safe 0 by decide) _ _ (by omega)]
      rw [clock,if_neg ht]
      simp [localRule]
    intro ht
    apply advance (ih.2 (by omega))
    rw [ih.1 _ (by decide),clock,if_pos (by omega),stock h _ _ (by decide)]
    rfl

theorem site (h : Safe x) (limit t : Nat) :
    run (capped limit x) t (-5)=if t≤limit+1 then wall (4+t) 5 else true := by
  rw [(joined h limit t).1 _ (by decide),clock]

theorem keep (h : Safe x) (limit t : Nat) (ht : t≤limit) (i : Int) (hi : -6≤i) :
    run (capped limit x) t i=run (start x) t i := by
  have bound (d : Nat) (hd : d≤limit+1) :
      run (capped limit x) d (-5)=run (start x) d (-5) := by
    rw [site h,if_pos hd,stock h _ _ (by decide)];rfl
  by_cases a : -5<i
  · exact (joined h limit t).2 (by omega) _ a
  by_cases b : i= -5
  · exact b.symm ▸ bound t (by omega)
  have e := bound (t+1) (by omega)
  rw [run,run,step,step,bound t (by omega),(joined h limit t).2 (by omega) (-5+1) (by omega),
    localRule,localRule,Bool.xor_left_inj] at e
  rw [show i= -6 by omega]
  exact e

theorem quiet (h : Safe x) (limit t : Nat) (ht : limit<t) :
    phase (run (capped limit x) t)=false := by
  have e := site h limit (t+1)
  rw [if_neg (by omega),run,step,show (-5:Int)-1= -6 by decide,
    show (-5:Int)+1= -4 by decide,localRule] at e
  apply Bool.eq_false_iff.mpr
  intro a
  simp only [phase,Bool.and_eq_true] at a
  rw [a.1.1.1.1.1.1,a.1.1.1.1.2] at e
  simp at e

end Rule30.Quick.Return.Cutoff
