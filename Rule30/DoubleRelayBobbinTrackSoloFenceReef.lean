import Rule30.Basic

/-! A period-fifteen stock, a loose single-bit trigger and a three-bit cap moving three sites west every six ticks. No eastern hypotheses beyond the cap. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

def stock (i : Int) : Bool := (0x1e5a : Nat).testBit (i%15).toNat

theorem cycle {i j : Int} (h : i%15=j%15) : stock i=stock j := by
  unfold stock
  rw [h]

private theorem check : ∀i : Fin 15, localRule (stock (↑i.val-1))
    (stock ↑i.val) (stock (↑i.val+1))=stock (↑i.val+3) := by decide +kernel

theorem rule (i : Int) :
    localRule (stock (i-1)) (stock i) (stock (i+1))=stock (i+3) := by
  let u : Fin 15 := ⟨(i%15).toNat,by omega⟩
  have a : (u.val:Int)=i%15 := by change (↑(i%15).toNat:Int)=_;omega
  rw [cycle (i:=i-1) (j:=↑u.val-1) (by omega),
      cycle (i:=i+1) (j:=↑u.val+1) (by omega),
      cycle (i:=i+3) (j:=↑u.val+3) (by omega),
      cycle (i:=i) (j:=↑u.val) (by omega)]
  exact check u

theorem evolution (t : Nat) (i : Int) : run stock t i=stock (i+3*↑t) := by
  induction t generalizing i with
  | zero => simp [run]
  | succ t ih =>
    rw [run,step,ih,ih,ih,show i-1+3*↑t=i+3*↑t-1 by omega,
      show i+1+3*↑t=i+3*↑t+1 by omega,rule]
    congr 1
    omega

/-- The loose form (false) requires one altered cell. The returning
form (true) has a three-cell cap. Both reserve the entire eastern
suffix for arbitrary data. -/
structure Front (x : Row) (d : Int) (b : Bool) : Prop where
  west : ∀i<d,x i=stock (i-d)
  cap : if b then x d=false ∧ x (d+1)=false ∧ x (d+2)=true else x d=true

private def edge (b : Bool) : Nat → Int
  | 0 | 1 | 2 => if b then 2 else 0
  | 3 => if b then 1 else -1
  | 4 => if b then 0 else -1
  | _ => -1

private def stripe (b : Bool) : Nat → Nat
  | 0 => if b then 16 else 4
  | 1 => if b then 25 else 7
  | 2 => if b then 15 else 1
  | 3 => if b then 0 else 2
  | 4 => if b then 1 else 2
  | _ => 2

private def ref (b : Bool) (t : Nat) (j : Int) :=
  if j≤ -3 then stock (j+3*↑t) else (stripe b t).testBit (j+2).toNat

private def Known (x : Row) (d : Int) (b : Bool) (t : Nat) :=
  ∀j≤edge b t,run x t (d+j)=ref b t j

private theorem bounds : ∀(b : Bool)(t : Fin 7),-1≤edge b t.val ∧ edge b t.val≤2 := by
  decide +kernel

private theorem table : ∀(b : Bool)(t : Fin 6)(q : Fin 6),
    let i := (q.val:Int)-3
    let n := t.val
    i≤edge b (n+1) →
    i≤edge b n ∧ (i+1≤edge b n ∨ ref b n i=true) ∧
    localRule (ref b n (i-1)) (ref b n i) (ref b n (i+1))=ref b (n+1) i := by
  decide +kernel

variable {x : Row} {d : Int} {b : Bool}

private theorem known0 (h : Front x d b) : Known x d b 0 := by
  intro j l
  rw [run,ref]
  split
  · rw [h.west _ (by omega),show d+j-d=j by omega]
    simp
  rename_i p
  have v := h.cap
  cases b <;> simp [edge,stripe] at l v ⊢
  · have e : j= -2 ∨ j= -1 ∨ j=0 := by omega
    rcases e with rfl|rfl|rfl
    · rw [h.west _ (by omega),show d+-2-d= -2 by omega];rfl
    · rw [h.west _ (by omega),show d+-1-d= -1 by omega];rfl
    · simpa using v
  · have e : j= -2 ∨ j= -1 ∨ j=0 ∨ j=1 ∨ j=2 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl
    · rw [h.west _ (by omega),show d+-2-d= -2 by omega];rfl
    · rw [h.west _ (by omega),show d+-1-d= -1 by omega];rfl
    · simpa using v.1
    · exact v.2.1
    · exact v.2.2

private theorem known (h : Front x d b) (t : Nat) (l : t≤6) : Known x d b t := by
  induction t with
  | zero => exact known0 h
  | succ t ih =>
    have e := bounds b ⟨t,by omega⟩
    have k := bounds b ⟨t+1,by omega⟩
    simp only at e k
    intro j r
    have a := ih (by omega)
    rw [run,step,show d+j-1=d+(j-1) by omega,show d+j+1=d+(j+1) by omega]
    by_cases g : j< -3
    · rw [a _ (by omega),a _ (by omega),a _ (by omega)]
      simp only [ref,if_pos (show j-1≤ -3 by omega),if_pos (show j≤ -3 by omega),
        if_pos (show j+1≤ -3 by omega),show j-1+3*↑t=j+3*↑t-1 by omega,
        show j+1+3*↑t=j+3*↑t+1 by omega,rule]
      congr 1
      omega
    have z := table b ⟨t,by omega⟩ ⟨(j+3).toNat,by omega⟩
    simp only [show (↑(j+3).toNat:Int)-3=j by omega] at z
    obtain ⟨u,v,w⟩ := z r
    rw [a _ (by omega),a _ u,←w]
    rcases v with v|v
    · rw [a _ v]
    simp [localRule,v]

theorem Front.before (h : Front x d b) {t : Nat} (l : t≤6) {i : Int} (r : i≤d-3) :
    run x t i=stock (i-d+3*↑t) := by
  have w : -1≤edge b t := (bounds b ⟨t,by omega⟩).1
  simpa only [ref,if_pos (show i-d≤ -3 by omega),show d+(i-d)=i by omega]
    using known h t l (i-d) (by omega)

theorem Front.move (h : Front x d b) : Front (run x 6) (d-3) true := by
  constructor
  · intro i r
    rw [h.before (by omega) (by omega)]
    exact cycle (by omega)
  have a : edge b 6= -1 := rfl
  have f := known h 6 (by omega)
  refine ⟨?_,?_,?_⟩
  · exact f (-3) (by omega)
  · rw [show d-3+1=d+(-2) by omega]
    rw [f (-2) (by omega)]
    cases b <;> decide
  rw [show d-3+2=d+(-1) by omega]
  rw [f (-1) (by omega)]
  cases b <;> decide

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
