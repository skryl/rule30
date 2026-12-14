import Rule30.Ruler

/-!
An array of independent two-state records. In the frame moving right at
one site per tick, every record changes state after 23 ticks, yet the
two rays at its left end have the same trace for both states.
-/
namespace Rule30.Quad.Hidden
open Packet Plan.Packed Ruler

def code : Bool → Nat
  | false => 0xf65e3542ab6340b40d167eecfcf51dcf5cecd59cc5989a935cdfcbe1a97a9fbd5b14ca9f0ca1971af5572abc95c32
  | true  => 0xf65e3542ab7113ee3e251d0461c50870f2861e45063c885bd95f8e027aabedcf56394a9f0ca1971af5572abc95c32

theorem marks (b : Bool) : (code b).testBit 0=false ∧ (code b).testBit 328=b := by
  decide +revert +kernel

theorem quiet (a b : Bool) : agree 46 (code a) (code b)=true := by
  decide +revert +kernel

theorem check (a b : Bool) :
    agree 372 (evolve (join 1 372 (code a) (code b)) 23) (code (!a))=true := by
  decide +revert +kernel

def bank (m : Row) : Row := fun j =>
  (code (m (j/372))).testBit (j%372).toNat

theorem block (m : Row) (i : Int) : Has (bank m) (372*i) 372 (code (m i)) := by
  intro k hk
  rw [bank,show (372*i+↑k)/372=i by omega,show ((372*i+↑k)%372).toNat=k by omega]

theorem data (m : Row) (i : Int) : bank m (372*i+328)=m i := by
  exact ((block m i) 328 (by decide)).symm.trans (marks _).2

theorem separate {m q : Row} (h : bank m=bank q) : m=q := by
  funext i
  rw [←data m i,h,data]

theorem move (m : Row) : frame (bank m) 23=bank (fun i => !m i) := by
  funext j
  let i := j/372
  let k := (j%372).toNat
  have hk : k<372 := by unfold k;omega
  have atj : 372*i+↑k=j := by unfold i k;omega
  have nxt := block m (i+1)
  rw [show 372*(i+1)=372*i+↑(372:Nat) by omega] at nxt
  have w := (((block m i).append nxt).after 23 (m:=372) (by decide)).replace
    (Nat.le_refl _) (check (m i) (m (i+1)))
  have a := w k hk
  have b := block (fun r => !m r) i k hk
  rw [frame,←atj,show 372*i+↑k+↑(23:Nat)=372*i+↑(23:Nat)+↑k by omega,
    ←a,←b]

theorem reset (m : Row) : frame (bank m) 46=bank m := by
  rw [show 46=23+23 by decide,add,move,move]
  simp

theorem repeats (m : Row) (n : Nat) : frame (bank m) (46*n)=bank m := by
  induction n with
  | zero => rw [Nat.mul_zero,origin]
  | succ n ih => rw [Nat.mul_succ,add,ih,reset]

theorem read (m : Row) (i : Int) (n : Nat) :
    frame (bank m) (23*n) (372*i+328)=(m i ^^ decide (n%2=1)) := by
  by_cases h : n%2=0
  · rw [show 23*n=46*(n/2) by omega,repeats,data,h]
    simp
  rw [show 23*n=46*(n/2)+23 by omega,add,repeats,move,data,show n%2=1 by omega]
  simp

theorem masked (m q : Row) (t : Nat) (i : Int) (hi : 0≤i) (lt : i<2) :
    frame (bank m) t i=frame (bank q) t i := by
  have early (a b : Row) (s : Nat) (h : s<23) :
      frame (bank a) s i=frame (bank b) s i := by
    have ha := (block a 0).replace (m:=46) (b:=code (b 0)) (by decide) (quiet _ _)
    rw [Int.mul_zero] at ha
    apply light_cone
    intro r lo up
    have c := ha r.toNat (by omega)
    have d := block b 0 r.toNat (by omega)
    rw [Int.mul_zero] at d
    rw [show 0+↑r.toNat=r by omega] at c d
    exact c.symm.trans d
  induction t using Nat.strongRecOn generalizing m q with
  | ind t prev =>
    by_cases h : t<23
    · exact early m q t h
    rw [show t=23+(t-23) by omega,add,add,move,move]
    exact prev _ (by omega) _ _

/-- The two-state records remain invisible to an arbitrary common
receiver to their left. -/
theorem sealed {x y m q : Row} (a : ∀ j≥0,x j=bank m j) (b : ∀ j≥0,y j=bank q j)
    (low : ∀ j<0,x j=y j) (t : Nat) : ∀ j<0,frame x t j=frame y t j := by
  induction t with
  | zero => rw [origin,origin];exact low
  | succ t ih =>
    have eq (r : Int) (up : r<2) : frame x t r=frame y t r := by
      by_cases e : r<0
      · exact ih r e
      have h : 0≤r := by omega
      rw [same a t r h,same b t r h,masked m q t r h up]
    intro j hj
    have tick (v : Row) : frame v (t+1) j =
        localRule (frame v t j) (frame v t (j+1)) (frame v t (j+2)) := by
      simp only [frame,run,step]
      congr 1 <;> congr 1 <;> omega
    rw [tick,tick,ih j hj,eq (j+1) (by omega),eq (j+2) (by omega)]

def blank : Row := fun _ => false

theorem periodic (j : Int) : bank blank (j+372)=bank blank j := by
  simp only [bank,blank,show (j+372)%372=j%372 by omega]

theorem finite {m : Row} {n : Nat} (h : ∀ i, i<0 ∨ ↑n≤i → m i=false)
    (j : Int) (far : j<0 ∨ 372*↑n≤j) : bank m j=bank blank j := by
  rw [bank,h (j/372) (by omega)]
  rfl

end Rule30.Quad.Hidden
