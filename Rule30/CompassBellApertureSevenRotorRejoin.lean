import Rule30.CompassBellApertureSevenRotorPulse

namespace Rule30.Watched.Control.Seven.Edge.Anchor
open Scan ScanHead Tag

theorem remove {a b c : Configuration} {i j : Nat}
    (p : table.Clear a i b) (q : table.Clear a j c) (v : i≤j) :
    ∃ k, table.Clear b k c := by
  induction p generalizing j with
  | nil => exact ⟨_,q⟩
  | more _ _ ih =>
    cases q with
    | nil => omega
    | more _ r => exact ih r (by omega)

theorem resume {a b c : Configuration} {k n : Nat} (h : Rotor.Within a b k)
    (p : table.Clear b n c) (w : k≤n) :
    ∃ l, table.Clear a l c := by
  obtain ⟨i,j,z,u,t,g⟩ := h
  obtain ⟨m,f⟩ := remove g p (by omega)
  exact ⟨_,t.add f⟩

variable {s : Row} {L R d i : Nat} {x : Line}

theorem Mirror.lengthBound (g : Mirror s L R d x) (q : ¬alarm.fires s) (u : 16≤d) :
    ∃ z,Mirror (step s) L R (d+1) z ∧
      ∃ m, (table.encode (frame L R d x)).length≤m ∧
      table.Clear (table.state 0 (frame L R d x)) m (table.state 0 (frame L R (d+1) z)) := by
  have a := g.next
  have b (j : Nat) (_ : j<width L R d) : Scan.probe scheme (Edge.phase d) x j=false :=
    Bool.eq_false_iff.mpr (fun e => q ((g.test j).mp e).2)
  have c := scans (room L R d) (Edge.phase d) x
  rw [notMarked scheme b _ _ a.appended,←Scan.twice] at c
  obtain ⟨n,v,y⟩ := c
  obtain ⟨j,p,r⟩ := progress scheme (again scheme (Scan.period (exponent L R d+1))
    (width L R d+scheme.extra) (Edge.phase d+1) Scan.clock
    (produceBy scheme (Edge.phase d) x) (produceBy scheme (Edge.phase d) x)
    (lastPhase (exponent L R d) (width L R d) x)) (by simp [third];omega)
  refine ⟨_,a,n+j,by have := fitsInside L R d x u;omega,?_⟩
  rw [frame,frame,Edge.later,growth]
  exact y.add r

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

def actual (b : Bool) (c : Configuration) :=
  if b then redirect c (address 0 (binary false false)) else CTS.next c


theorem Mirror.issue (g : Mirror s L R d x) (u : 16≤d) (a : d%7=0)
    (l : 1<i) (r : i≤15*R+d) (w : s i=true) (b : Bool)
    (q : ¬alarm.fires (if b then flip s i else s)) :
    ∃ c, table.Clear (table.state 0 (frame L R d x))
        (relative (exponent L R d) d (d+L+i) (binary true false)) c ∧
      Fires 0 (binary true false) c ∧
      ∃ z m, table.Clear (actual b c) m (table.state 0 (frame L R (d+1) z)) ∧
        Mirror (step (if b then flip s i else s)) L R (d+1) z := by
  let y := if b then Anchor.alter x (d+L+i) false else x
  have k : Mirror (if b then flip s i else s) L R d y := by
    cases b
    · exact g
    have t := g.alter l r
    rw [w] at t;exact t
  obtain ⟨c,p,f,t⟩ := Rotor.aligned (L:=L) (R:=R) (d:=d) (i:=d+L+i) (x:=x) (y:=y)
    (by unfold width;omega) (by intro j h;cases b <;> simp [y,Anchor.alter,h])
  have h : Edge.phase d=Edge.phase 0 := Fin.ext (by simp only [Edge.phase,a])
  rw [g.value l,w] at p f
  have e : Fires 0 (binary true false) c := by
    simpa only [Fires,address,symbol,h] using f
  have v : redirect c (address d (y (d+L+i)))=actual b c := by
    cases b
    · simp only [y,Bool.false_eq_true,if_false,g.value l,w,actual]
      exact Rotor.same f
    simp only [y,if_true,Anchor.alter,actual,address,symbol,h]
  rw [v] at t
  obtain ⟨z,o,m,bound,j⟩ := k.lengthBound q u
  obtain ⟨n,gap⟩ := resume t j bound
  exact ⟨c,p,e,z,n,gap,o⟩

end Rule30.Watched.Control.Seven.Edge.Anchor
