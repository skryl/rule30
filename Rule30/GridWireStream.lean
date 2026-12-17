import Rule30.GridWireRoutes

/-!
The nonlinear gate is the beginning of an unbounded chain of physical
dependencies. Only the marker and three gate inputs precede the raw
tape. A change to the next contributing tape digit flips the operand
and the new write, while preserving every earlier sample.
-/
namespace Rule30.Grid.Wire.Stream
open Beat (load)
open Head (time lag operand differs)
open Peres (Data index put)

def install (m : Nat) (p : Data) (w : Digits) := load (put m p w)
def beginTime (m : Nat) := index m+4
def visit (m : Nat) (p : Data) (w : Digits) :=
  time (install m p w) 1 (beginTime m)

theorem tail {w v : Digits} {k : Nat} (m : Nat) (p : Data) (h : differs w v k) :
    differs (put m p w) (put m p v) (beginTime m+k) := by
  unfold beginTime
  constructor
  · rw [(Peres.literal _ _ w).2,(Peres.literal _ _ v).2]
    exact h.1
  intro j l
  by_cases d : index m+4≤j
  · obtain ⟨n,g⟩ : ∃ n,j=index m+4+n := ⟨j-(index m+4),by omega⟩
    rw [g,(Peres.literal _ _ w).2,(Peres.literal _ _ v).2]
    exact h.2 _ (by omega)
  by_cases a : j<index m
  · simp [put,a]
  rcases show j=index m ∨ j=index m+1 ∨ j=index m+2 ∨ j=index m+3 by omega with
    e|e|e|e <;> rw [e] <;> simp (disch := omega) [put]

theorem first_link (m : Nat) (p : Data) (w : Digits) :
    let x := install m p w
    let t := beginTime m
    Peres.called x (index m) ∧ run x t 1=(p.d ^^ (p.b && p.c)) ∧
      lag (run x t) 1=(if p.b ^^ p.c then 2 else 1) := by
  obtain ⟨h,_,_,z,b,_⟩ := Peres.written (Peres.literal m p w).1
  refine ⟨h,z,?_⟩
  change (if run (load (put m p w)) (index m+4) 2 then (2:Nat) else 1)=_
  rw [b]

/-- Each selected sample depends on a distinct fresh digit of the
trailing literal word. A lag of two can skip one digit in this chain.
The fixed column itself receives every digit, with no omissions. -/
theorem step_link (m : Nat) (p : Data) (w : Digits) (j : Nat) :
    let x := install m p w
    let t := visit m p w j
    let u := visit m p w (j+1)
    let r := lag (run x t) 1
    beginTime m+j≤t ∧ t<u ∧ u≤t+2 ∧
      run x u 1=(run x t 1 ^^ operand (run x t) 1) ∧
      run (DelayWord.replace (run x t) 1 (!run x t 1)) r 1= !run x u 1 ∧
      ∀ v,differs w v (u-beginTime m-1) →
        let y := install m p v
        (∀ s<u,run x s 1=run y s 1) ∧ lag (run y t) 1=r ∧
        operand (run x t) 1≠operand (run y t) 1 ∧ run x u 1≠run y u 1 := by
  let x := install m p w
  let t := visit m p w j
  let r := lag (run x t) 1
  have b : 1≤r ∧ r≤2 := Head.bounds _ _
  have l : beginTime m+j≤t := (Head.speed x 1 (beginTime m) j).1
  have q := Head.chain x 1 (beginTime m) j
  refine ⟨l,show t<t+r by omega,show t+r≤t+2 by omega,q.1,q.2,?_⟩
  intro v h
  change differs w v (t+r-beginTime m-1) at h
  have g := tail m p h
  have a : 1≤beginTime m := by unfold beginTime;omega
  obtain ⟨k,f⟩ : ∃ k,t=k+1 := ⟨t-1,by omega⟩
  rw [show beginTime m+(t+r-beginTime m-1)=k+r by omega] at g
  unfold r at g
  rw [f] at g
  let y := install m p v
  change (∀ s<t+r,run x s 1=run y s 1) ∧ lag (run y t) 1=r ∧
    operand (run x t) 1≠operand (run y t) 1 ∧ run x (t+r) 1≠run y (t+r) 1
  unfold r
  rw [f]
  exact Beat.fresh g

theorem every {w v : Digits} {k : Nat} (m : Nat) (p : Data) (h : differs w v k) :
    let x := install m p w
    let y := install m p v
    let t := beginTime m+k+1
    (∀ u<t,run x u 1=run y u 1) ∧ run x t 1≠run y t 1 ∧
      lag (run x (t+1)) 1≠lag (run y (t+1)) 1 := by
  have g := tail m p h
  have d := Beat.difference g
  have f := (d.after (beginTime m+k+1)).1
  rw [show -↑(beginTime m+k)+↑(beginTime m+k+1:Nat)=(1:Int) by omega] at f
  exact ⟨fun u l => (d.after u).2 _ (by omega),f,(Beat.choice g).2⟩

/-- For an ordinary finite word only a finite part of the spatially
periodic carrier changes. The high-index half-line is untouched. -/
def finite (w : List Bool) : Digits := fun j => w[j]?.getD false

theorem exterior (m : Nat) (p : Data) (w : List Bool) (i : Int)
    (l : i≤ -↑(beginTime m+w.length) ∨ 0<i) :
    install m p (finite w) i=Beat.clock 0 i := by
  unfold install load
  split
  next g =>
    obtain ⟨k,h⟩ : ∃ k,(-i).toNat=beginTime m+k :=
      ⟨(-i).toNat-beginTime m,by omega⟩
    unfold beginTime at h
    rw [h,(Peres.literal _ _ _).2,finite,List.getElem?_eq_none (by unfold beginTime at l;omega)]
    simp
  rfl

end Rule30.Grid.Wire.Stream
