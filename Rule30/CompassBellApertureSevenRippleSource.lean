import Rule30.CompassBellApertureSevenRippleCopies

namespace Rule30.Watched.Control.Seven.Edge.Anchor
open Scan ScanHead
open Ripple (Observed inject)
open Twist (remaining)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

def toggleAt (b e : Bool) (c : Configuration) :=
  if e then redirect c (address 0 (binary (!b) false)) else CTS.next c

inductive Probes : Configuration → List (Bool × Bool) → Configuration → Prop
  | finish {a j z} (p : table.Clear a j z) : Probes a [] z
  | probe {a j c b e cs z} (p : table.Clear a j c)
      (f : Fires 0 (binary b false) c) (v : ¬table.Mark c)
      (t : Probes (toggleAt b e c) cs z) : Probes a ((b,e)::cs) z

theorem Probes.before {a b c : Configuration} {cs : List (Bool × Bool)} {j : Nat}
    (e : Probes b cs c) (p : table.Clear a j b) : Probes a cs c := by
  cases e with
  | finish h => exact .finish (p.add h)
  | probe h f v t => exact .probe (p.add h) f v t

variable {s : Row} {L R d i r : Nat} {x : Line}

theorem Mirror.probe (g : Mirror s L R d x) (u : 16≤d) (a : d%7=0)
    (l : 1<i) (r : i≤15*R+d) (b e : Bool) (w : s i=b)
    (q : ¬alarm.fires (if e then flip s i else s)) :
    ∃ j c,table.Clear (table.state 0 (frame L R d x)) j c ∧ Fires 0 (binary b false) c ∧
      ∃ z m, table.Clear (toggleAt b e c) m (table.state 0 (frame L R (d+1) z)) ∧
        Mirror (step (if e then flip s i else s)) L R (d+1) z := by
  let y := if e then Anchor.alter x (d+L+i) (!b) else x
  have k : Mirror (if e then flip s i else s) L R d y := by
    cases e
    · exact g
    have t := g.alter l r
    rw [w] at t;exact t
  obtain ⟨c,p,f,t⟩ := Rotor.aligned (L:=L) (R:=R) (d:=d) (i:=d+L+i) (x:=x) (y:=y)
    (by unfold width;omega) (by intro j h;cases e <;> simp [y,Anchor.alter,h])
  have h : Edge.phase d=Edge.phase 0 := Fin.ext (by simp only [Edge.phase,a])
  rw [g.value l,w] at p f
  have f' : Fires 0 (binary b false) c := by
    simpa only [Fires,address,symbol,h] using f
  have v : redirect c (address d (y (d+L+i)))=toggleAt b e c := by
    cases e
    · simp only [y,Bool.false_eq_true,if_false,g.value l,w,toggleAt]
      exact Rotor.same f
    simp only [y,if_true,Anchor.alter,toggleAt,address,symbol,h]
  rw [v] at t
  obtain ⟨z,o,m,bound,j⟩ := k.lengthBound q u
  obtain ⟨n,gap⟩ := resume t j bound
  exact ⟨_,c,p,f',z,n,gap,o⟩

theorem Mirror.diagnostics (cs : List Ripple.Slot) (b : Bool)
    (g : Mirror s L R d x) (u : 16≤d) (a : d%7=0)
    (l : r+5*cs.length≤R) (q : Observed r cs b s) :
    ∃ z,Probes (table.state 0 (frame L R d x)) (Ripple.log cs b)
        (table.state 0 (frame L R (d+280*cs.length) z)) ∧
      Mirror (Ripple.play r cs s) L R (d+280*cs.length) z := by
  induction cs generalizing s d x b with
  | nil => exact ⟨x,.finish (.nil _),g⟩
  | cons k cs ih =>
    simp only [List.length_cons] at l ⊢
    cases k with
    | ordinary j =>
      obtain ⟨v,f⟩ := q
      obtain ⟨_,_,_,p,w⟩ := g.track 280 v
      obtain ⟨z,m,t⟩ := ih _ w (by omega) (by omega) (by omega) f
      rw [show d+280*(cs.length+1)=d+280+280*cs.length by omega]
      exact ⟨z,m.before p,t⟩
    | probe e =>
      obtain ⟨v,f,q',k⟩ := q
      obtain ⟨_,_,_,p,w⟩ := g.track 28 v
      let j := remaining r (Ripple.code cs)
      let i := 15*j+74
      have h : (↑i:Int)=Ripple.site j := by unfold i Ripple.site;omega
      have m : j=r+5*cs.length := by simp [j,remaining,Ripple.code]
      have z : (if e then flip (run s 28) i else run s 28)=inject s j e := by rw [h];rfl
      obtain ⟨_,c,p0,f0,_,_,k0,t0⟩ := w.probe (i:=i) (by omega) (by omega)
        (by unfold i;omega) (by unfold i;omega) b e (by rw [h];exact f)
        (by rw [z];exact q' 0 (by decide))
      rw [z] at t0
      obtain ⟨_,_,_,p1,t1⟩ := t0.track 251 (by
        intro i u
        change ¬alarm.fires (run (run (inject s j e) 1) i)
        rw [←run_add]
        exact q' _ (by omega))
      rw [show step (inject s j e)=run (inject s j e) 1 by rfl,←run_add] at t1
      obtain ⟨y,p2,t2⟩ := ih _ t1 (by omega) (by omega) (by omega) k
      rw [show d+280*(cs.length+1)=d+28+1+251+280*cs.length by omega]
      exact ⟨y,.probe (p.add p0) f0 (Rotor.unmarked f0) (p2.before (k0.add p1)),t2⟩

end Rule30.Watched.Control.Seven.Edge.Anchor
