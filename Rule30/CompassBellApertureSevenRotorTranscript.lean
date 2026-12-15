import Rule30.CompassBellApertureSevenRotorIndicator

/-!
A source transcript alternates ordinary clear stretches with the
listed generated instructions. A false command executes the ordinary
source step. A true command uses one different appendant and preserves
the phase advance and head consumption.
-/
namespace Rule30.Watched.Control.Seven.Edge.Anchor
open Scan ScanHead

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

inductive Commands : Configuration → List Bool → Configuration → Prop
  | finish {a j z} (p : table.Clear a j z) : Commands a [] z
  | issue {a j c b cs z k d} (p : table.Clear a j c) (f : Fires 0 (binary true false) c)
      (v : ¬table.Mark c) (t : table.Clear (actual b c) k d)
      (w : Fires 6 (binary (!b) false) d) (e : Commands (CTS.next d) cs z) : Commands a (b::cs) z

theorem Commands.before {a b c : Configuration} {cs : List Bool} {j : Nat}
    (e : Commands b cs c) (p : table.Clear a j b) : Commands a cs c := by
  cases e with
  | finish h => exact .finish (p.add h)
  | issue h f v t w r => exact .issue (p.add h) f v t w r

theorem Commands.unchanged {a c : Configuration} {cs : List Bool}
    (e : Commands a cs c) (q : Rotor.count cs=0) : ∃ j,table.Clear a j c := by
  induction e with
  | finish h => exact ⟨_,h⟩
  | @issue a j c b cs z k d p f v t w e ih =>
    cases b
    · obtain ⟨n,h⟩ := ih (by simpa [Rotor.count] using q)
      exact ⟨_,p.add (.more v (t.add (.more (Rotor.unmarked w) h)))⟩
    simp [Rotor.count] at q

theorem phases (b : Bool) :
    (address 0 (binary b false)).val=27+15*b.toNat ∧
    (table.program.rules (address 0 (binary b false))).length=3384+846*b.toNat := by
  cases b <;> decide +kernel

variable {s : Row} {L R d r : Nat} {x : Line}

theorem Mirror.chosen (g : Mirror s L R d x) (u : 16≤d) (a : d%7=0)
    (l : r+2≤R) (w : s (Rotor.site r)=true) (b : Bool)
    (q : ∀ i<Rotor.length b,¬alarm.fires (run (Rotor.act r b s) i))
    (seen : Rotor.Veto r b (Rotor.act r b s)) :
    ∃ j c, table.Clear (table.state 0 (frame L R d x)) j c ∧ Fires 0 (binary true false) c ∧
      ∃ a v, table.Clear (actual b c) a v ∧ Fires 6 (binary (!b) false) v ∧
      ∃ z m, table.Clear (CTS.next v) m (table.state 0 (frame L R (d+Rotor.length b) z)) ∧
        Mirror (run (Rotor.act r b s) (Rotor.length b)) L R (d+Rotor.length b) z := by
  let i := 15*r+18
  have p : (↑i:Int)=Rotor.site r := by unfold i Rotor.site;omega
  have e : (if b then flip s i else s)=Rotor.act r b s := by rw [p];rfl
  have v : 0<Rotor.length b := by cases b <;> decide
  obtain ⟨c,h,f,z,m,o,k⟩ := g.issue u a (i:=i) (by unfold i;omega) (by unfold i;omega)
    (by rw [p,w]) b (by rw [e];exact q 0 v)
  rw [e] at k
  have bound : 56≤Rotor.length b := by cases b <;> decide
  obtain ⟨n,y,_,t,g'⟩ := k.track 54 (by
    intro j w
    change ¬alarm.fires (run (run (Rotor.act r b s) 1) j)
    rw [←run_add];exact q _ (by omega))
  have v' : step (Rotor.act r b s)=run (Rotor.act r b s) 1 := rfl
  rw [v',←run_add] at g'
  have pos : (↑(15*r+2:Nat):Int)=Rotor.contact r+1 := by unfold Rotor.contact;omega
  obtain ⟨_,reply,_,_,u0,y0,u1,g1⟩ := g'.indicator (i:=15*r+2)
    (by omega) (by omega) (by omega) (by omega) b
    (by rw [pos];exact seen.2) (q 55 (by omega))
  obtain ⟨_,_,_,a1,g2⟩ := g1.track (Rotor.length b-56) (by
    intro j w
    change ¬alarm.fires (run (run (Rotor.act r b s) 56) j)
    rw [←run_add];exact q _ (by omega))
  have eq : d+1+54+1+(Rotor.length b-56)=d+Rotor.length b := by omega
  rw [eq] at a1 g2
  have t' : step (run (Rotor.act r b s) (1+54))=run (Rotor.act r b s) 56 := rfl
  rw [t',←run_add,show 56+(Rotor.length b-56)=Rotor.length b by omega] at g2
  exact ⟨_,c,h,f,_,reply,(o.add t).add u0,y0,_,_,u1.add a1,g2⟩

theorem Mirror.execute (cs : List Bool) (g : Mirror s L R d x) (u : 16≤d) (a : d%7=0)
    (l : r+2*cs.length≤R) (q : Rotor.Clear r cs s) :
    ∃ z, Commands (table.state 0 (frame L R d x)) cs
        (table.state 0 (frame L R (d+Rotor.cost cs) z)) ∧
      Mirror (Rotor.play r cs s) L R (d+Rotor.cost cs) z := by
  induction cs generalizing s d x with
  | nil => exact ⟨x,.finish (.nil _),g⟩
  | cons b cs ih =>
    simp only [List.length_cons] at l
    obtain ⟨w,k,seen,f⟩ := q
    obtain ⟨_,_,p,t,_,_,q0,w0,_,_,o,h⟩ := g.chosen u a (by omega) w b k seen
    have m : (d+Rotor.length b)%7=0 := by cases b <;> simp [Rotor.length] <;> omega
    obtain ⟨y,e,v⟩ := ih h (by omega) m (by omega) f
    rw [Rotor.cost,←Nat.add_assoc,Rotor.play]
    exact ⟨_,.issue p t (Rotor.unmarked t) q0 w0 (e.before o),v⟩

end Rule30.Watched.Control.Seven.Edge.Anchor
