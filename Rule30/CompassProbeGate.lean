import Rule30.CompassProbeRail

/-!
At a departure A from the background the first change after five
ticks is at C, D or E. Both the control cells and the selected
address are chosen by the data already on the tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe
open Ruler
open Plan.Packed (join join_left join_right pack pack_bit pack_lt)
open Four (sweep)

def mode (j : Int) := decide (j%5=1 ∨ j%5=4)

def route (m a b c : Bool) : Nat :=
  if a≠b then 2 else if c=m then 3 else 4

def offset (x : Row) (j : Int) := route (mode j) (x j) (x (j-1)) (x (j-2))

theorem offset.range (x : Row) (j : Int) : 2≤offset x j ∧ offset x j≤4 := by
  rw [offset,route]
  split
  · decide
  split <;> decide

structure Gate (x : Row) (j : Int) : Prop where
  mark : x j=(!rail j)
  right : ∀ k, j<k → k≤j+13 → x k=rail k

private def encode (p : Fin 5) (u : Fin 16) (v : Fin 32) :=
  join 1 18 (pack (fun k =>
    if k<4 then u.val.testBit k else
    if k=4 then !rail p.val else
    rail (p.val+(k:Int)-4)) 18) v.val

private def choose (p : Fin 5) (u : Fin 16) :=
  route (mode p.val) (!rail p.val) (u.val.testBit 3) (u.val.testBit 2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem short : ∀ p : Fin 5, ∀ u : Fin 16,
    let w := encode p u 0
    let first := 4-choose p u
    ∀ i : Fin 5, first≤i.val →
      (sweep 1 w 5).testBit i.val=(w.testBit i.val ^^ decide (first=i.val)) := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem long : ∀ p : Fin 5, ∀ u : Fin 16, ∀ v : Fin 32,
    let w := encode p u v
    let i := 4-choose p u
    (sweep 1 w 10).testBit i=w.testBit i := by
  decide +kernel

variable {x : Row} {j : Int}

private def phase (j : Int) : Fin 5 := ⟨(j%5).toNat,by omega⟩
private def lower (x : Row) (j : Int) : Fin 16 :=
  ⟨pack (fun k => x (j-4+k)) 4,pack_lt ..⟩
private def upper (x : Row) (j : Int) : Fin 32 :=
  ⟨pack (fun k => x (j+14+k)) 5,pack_lt ..⟩

private theorem Gate.correct (h : Gate x j) :
    choose (phase j) (lower x j)=offset x j := by
  have a : (↑(phase j).val:Int)=j%5 := by unfold phase;simp;omega
  rw [choose,offset,h.mark,a,show rail (j%5)=rail j by simp [rail],
    show mode (j%5)=mode j by simp [mode]]
  simp only [lower,pack_bit,show decide (3<4)=true by decide,
    show decide (2<4)=true by decide,Bool.true_and]
  rw [show j-4+↑(3:Nat)=j-1 by omega,show j-4+↑(2:Nat)=j-2 by omega]

private theorem Gate.code (h : Gate x j) (v : Fin 32) (k : Nat)
    (lo : k<23) (hi : k<18 ∨ v=upper x j) :
    x (j-4+k)=(encode (phase j) (lower x j) v).testBit k := by
  have a : (↑(phase j).val:Int)=j%5 := by unfold phase;simp;omega
  rw [encode]
  by_cases b : k<18
  · rw [show ∀ l y : Nat, (join 1 18 l y).testBit k=l.testBit k by
      intro l y
      simpa [Plan.Packed.bit] using join_left (L:=1) (j:=0) (x:=l) (y:=y) (by decide) b,
      pack_bit,decide_eq_true b,Bool.true_and]
    split
    · rename_i b
      simp [lower,pack_bit,b]
    split
    · rename_i b
      rw [show j-4+↑k=j by omega,h.mark,a]
      simp [rail]
    rw [h.right _ (by omega) (by omega),a,rail,rail,
      show (j-4+↑k)%5=(j%5+↑k-4)%5 by omega]
  rw [show ∀ l y : Nat, (join 1 18 l y).testBit k=y.testBit (k-18) by
    intro l y
    simpa [Plan.Packed.bit] using join_right (L:=1) (n:=18) (i:=k) (j:=0) (x:=l)
      (y:=y) (by omega),show v=upper x j by exact hi.resolve_left (by omega)]
  simp only [upper,pack_bit,decide_eq_true (show k-18<5 by omega),Bool.true_and,
    show j+14+↑(k-18:Nat)=j-4+k by omega]

theorem Gate.write (h : Gate x j) (k : Nat) (hk : k≤offset x j) :
    frame x 5 (j-k)=(x (j-k) ^^ decide (offset x j=k)) := by
  obtain ⟨lo,hi⟩ := offset.range x j
  let w := encode (phase j) (lower x j) 0
  have eq : ∀ i : Nat, i<5+2*5 → x (j-4+i)=w.testBit i :=
    fun i hi => h.code _ i (by omega) (.inl (by omega))
  let a : Fin 5 := ⟨4-k,by omega⟩
  have e := short (phase j) (lower x j) a (by rw [h.correct];dsimp [a];omega)
  dsimp only [a] at e
  rw [h.correct] at e
  rw [show j-↑k=j-4+↑(4-k:Nat) by omega,Duplex.clip _ _ eq _ (by omega),e,
    eq _ (by omega),show decide (4-offset x j=4-k)=decide (offset x j=k) by simp;omega]

theorem Gate.restore (h : Gate x j) :
    frame x 10 (j-offset x j)=x (j-offset x j) := by
  obtain ⟨lo,hi⟩ := offset.range x j
  let w := encode (phase j) (lower x j) (upper x j)
  have eq : ∀ i : Nat, i<3+2*10 → x (j-4+i)=w.testBit i :=
    fun i hi => h.code _ i hi (.inr rfl)
  have e := long (phase j) (lower x j) (upper x j)
  dsimp only at e
  rw [h.correct] at e
  rw [show j-↑(offset x j)=j-4+↑(4-offset x j:Nat) by omega,
    Duplex.clip _ _ eq _ (by omega),eq _ (by omega),e]


def compute (m a b c d : Bool) := d ^^ ((!m) ^^ ((a==b) && c))

set_option maxRecDepth 5000 in
private theorem logic : ∀ p : Fin 5, ∀ u : Fin 16,
    let w := encode p u 0
    (sweep 1 w 5).testBit 1=compute (mode p.val)
      (w.testBit 4) (w.testBit 3) (w.testBit 2) (w.testBit 1) := by decide +kernel

theorem Gate.logic (h : Gate x j) :
    frame x 5 (j-3)=compute (mode j) (x j) (x (j-1)) (x (j-2)) (x (j-3)) := by
  let w := encode (phase j) (lower x j) 0
  have eq : ∀ i : Nat, i<5+2*5 → x (j-4+i)=w.testBit i :=
    fun i hi => h.code _ i (by omega) (.inl (by omega))
  have a : (↑(phase j).val:Int)=j%5 := by unfold phase;simp;omega
  have q := Probe.logic (phase j) (lower x j)
  dsimp only at q
  rw [a,show mode (j%5)=mode j by simp [mode]] at q
  rw [show j-3=j-4+↑(1:Nat) by omega,Duplex.clip _ _ eq _ (by omega),q]
  rw [show (encode (phase j) (lower x j) 0)=w from rfl,← eq _ (by omega),
    ← eq _ (by omega),← eq _ (by omega),← eq _ (by omega)]
  congr 2 <;> omega

end Rule30.Rotor.Front.Pair.Compass.Probe
