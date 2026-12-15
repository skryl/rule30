import Rule30.CompassBellApertureSevenQuayLocal

namespace Rule30.Watched.Control.Seven.Edge.Quay
variable {driver : Driver}
open Well (Time Token Tape datum parts cells copyTo Via)
open Scan (Line Digit binary bit tag lag)

def Leg (σ : Processor driver) (v : Well.Event) (a b : Well.Config σ) :=
  ∃ d z,0<d ∧ (Well.scanner σ).Clear a d z ∧ Well.Journey σ v z b

theorem Leg.journey {σ : Processor driver} {v : Well.Event} {a b : Well.Config σ}
    (h : Leg σ v a b) : Well.Journey σ v a b := by
  obtain ⟨d,z,_,f,g⟩ := h
  exact g.pre ⟨d,f⟩

variable (c : Track driver) (r : Nat) (p : Well.Past) (t : Nat) (σ : Processor driver)
variable {n x k : Nat}

private theorem pad (h : Well.Blank n x) (l : 6≤n) :
    parts (n-1) (write (phase t) (tick (c.pulse t) x))++Well.blanks (phase (t+1))=
      parts (n+1) (write (phase t) (tick (c.pulse t) x)) := by
  have f (i : Nat) (u : n≤i+1) :
      write (phase t) (tick (c.pulse t) x) i=[datum (phase (t+1)) 0] := by
    have k : i≠2 := by omega
    rw [write,if_neg (fun q => k q.1),info,stepBlank h l _ i (by omega),decide_eq_false k,move]
    rfl
  rw [Well.more,f n (by omega),show parts n (write (phase t) (tick (c.pulse t) x))=
      parts (n-1) (write (phase t) (tick (c.pulse t) x))++[datum (phase (t+1)) 0] by
    conv => lhs;rw [show n=n-1+1 by omega,Well.more]
    rw [f (n-1) (by omega)],List.append_assoc]
  rfl

theorem split (h : Well.Blank n x) (l : 6≤n) :
    let a := Well.result σ (phase t) (line c r p t x)
    parts (r+c.width+1+n) a++Well.blanks (phase (t+1)) =
      parts (r+1+c.width+1) a++parts (n+1) (write (phase t) (tick (c.pulse t) x)) := by
  let a := Well.result σ (phase t) (line c r p t x)
  have f : parts (n-1) (fun i => a (r+c.width+2+i))=
      parts (n-1) (write (phase t) (tick (c.pulse t) x)) :=
    Well.congr (fun i _ => dataStep _ _ _ _ _ _ _)
  dsimp only
  rw [show r+c.width+1+n=r+c.width+2+(n-1) by omega,Well.splitParts,f,
    List.append_assoc,pad _ _ h l,show r+c.width+2=r+1+c.width+1 by omega]

theorem outputs (h : Well.Blank n x) (l : 6≤n) (e : Bool) :
    let y := tick (c.pulse t) x
    let z := line c (r+1) (retired c r p t x) (t+1) (edit (phase t) e y)
    Via σ (report (phase t) e y (n+1)) 1
      (parts (r+c.width+1+n) (Well.result σ (phase t) (line c r p t x))++Well.blanks (phase (t+1))) 1
      (cells (r+1+c.width+1+(n+1)) (fun i => copyTo (phase (t+1)) (z i))) := by
  dsimp only
  let y := tick (c.pulse t) x
  let z := line c (r+1) (retired c r p t x) (t+1) (edit (phase t) e y)
  have w := west c r p t x σ (edit (phase t) e y)
  have u := wrote σ (phase t) y e (n+1)
  rw [move] at u
  rw [split _ _ _ _ _ h l,w,Well.splitCells (r+1+c.width+1) (n+1)]
  simp only [atData]
  exact u.pre (Well.strand σ (phase (t+1)) (r+1+c.width+1) z)

theorem epochLeg (h : Well.Blank n x) (l : 6≤n)
    (q : r+c.width+1+n≤2^k) (e : Bool) :
    let y := tick (c.pulse t) x
    let z := line c (r+1) (retired c r p t x) (t+1) (edit (phase t) e y)
    Leg σ (report (phase t) e y (n+1))
      ((Well.scanner σ).state 0 (Well.board k (r+c.width+1+n) (phase t) (line c r p t x)))
      ((Well.scanner σ).state 0 (Well.board (k+1) (r+1+c.width+1+(n+1)) (phase (t+1)) z)) := by
  have a := Well.rounds σ q (phase t) (line c r p t x)
  rw [endPhase c r p t h l q,Well.issued,←Scan.twice] at a
  obtain ⟨d,w,v⟩ := a
  have u := Well.reset σ (k+1) _ _ _ (outputs c r p t σ h l e)
  simp only [List.append_assoc] at v u
  rw [←move t] at u
  dsimp only
  rw [←move t]
  exact ⟨d,_,w,v,u⟩

theorem epoch (h : Well.Blank n x) (l : 6≤n)
    (q : r+c.width+1+n≤2^k) (e : Bool) :
    let y := tick (c.pulse t) x
    let z := line c (r+1) (retired c r p t x) (t+1) (edit (phase t) e y)
    Well.Journey σ (report (phase t) e y (n+1))
      ((Well.scanner σ).state 0 (Well.board k (r+c.width+1+n) (phase t) (line c r p t x)))
      ((Well.scanner σ).state 0 (Well.board (k+1) (r+1+c.width+1+(n+1)) (phase (t+1)) z)) := by
  exact (epochLeg c r p t σ h l q e).journey

end Rule30.Watched.Control.Seven.Edge.Quay
