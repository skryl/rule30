import Rule30.CompassBellCrestTempoField

namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field
open Turn (Present path pathStep)

def input (v : Nat) := (16,2^9*v+packet)

def choose (a b c d e f : Bool) :=
  if a then !(b && ((c != d) || (c && d && !e && !f)))
  else !(!b && !c && d)

def write (x : Row) (j : Int) :=
  choose (x (j+1)) (x (j+2)) (x (j+3)) (x (j+4)) (x (j+5)) (x (j+6))

def issue (v : Nat) :=
  choose (v.testBit 1) (v.testBit 2) (v.testBit 3) (v.testBit 4) (v.testBit 5) (v.testBit 6)

set_option maxHeartbeats 6000000 in
theorem checkWrite : ∀v : Fin 128,
    let y := path (input v.val) 8
    2≤y.1 ∧ y.2.testBit 0=false ∧
      (v.val.testBit 0=false → y.2.testBit 1=issue v.val) := by decide +kernel

variable {x : Row} {j : Int} {v : Nat}

theorem West.track (p : West x j) (w : Strip x j 7 v) (t : Nat) :
    Present x (j-9) t (path (input v) t) := by
  apply pathStep
  rw [Present,Ruler.origin]
  exact Pace.join (l:=9) p.last w (by decide)

theorem West.low (p : West x j) : run x 8 (j-1)=false := by
  obtain ⟨v,l,w⟩ := Restart.packed x j 7
  have h := p.track w 8
  rw [Present] at h
  obtain ⟨a,b,_⟩ := checkWrite ⟨v,l⟩
  have g := (h 0 (Nat.lt_of_lt_of_le (by decide : 0<2) a)).trans b
  rwa [Ruler.frame,show j-9+↑(0:Nat)+↑(8:Nat)=j-1 by omega] at g

theorem West.writes (p : West x j) (h : x j=false) :
    run x 8 j=write x j := by
  obtain ⟨v,l,w⟩ := Restart.packed x j 7
  have z := p.track w 8
  rw [Present] at z
  obtain ⟨a,_,c⟩ := checkWrite ⟨v,l⟩
  have e (i : Int) (lo : 0≤i) (hi : i<7) : x (j+i)=v.testBit i.toNat := by
    have g := w i.toNat (by omega)
    rwa [show j+↑i.toNat=j+i by omega] at g
  have f := c (show v.testBit 0=false by
    have g := w 0 (by decide);rw [Int.natCast_zero,Int.add_zero] at g;exact g.symm.trans h)
  have g := (z 1 a).trans f
  rw [Ruler.frame,show j-9+↑(1:Nat)+↑(8:Nat)=j by omega] at g
  rw [write,e 1 (by decide) (by decide),e 2 (by decide) (by decide),
    e 3 (by decide) (by decide),e 4 (by decide) (by decide),
    e 5 (by decide) (by decide),e 6 (by decide) (by decide)]
  exact g

def Run (x : Row) (j : Int) := West x j ∧ x j=false
theorem West.restored (p : West x j) : Run (run x 8) (j-1) := ⟨p.next,p.low⟩

theorem Run.forever (p : Run x j) (n : Nat) :
    Run (run x (8*n)) (j-↑n) := by
  induction n with
  | zero => simpa only [Nat.mul_zero,run,Int.natCast_zero,Int.sub_zero] using p
  | succ n ih =>
    rw [Nat.mul_succ,run_add,show j-↑(n+1)=j-↑n-1 by omega]
    exact ih.1.restored

theorem Run.next (p : Run x j) : run x 8 (j-1+1)=write x j := by
  rw [Int.sub_add_cancel]
  exact p.1.writes p.2

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field
