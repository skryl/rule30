import Rule30.CompassCaliperTime

/-!
Diagnostic comparison at the last strobe of a record.
Changing only the old blank threshold to one reverses the
two-head outcome. This change is made on a comparison row,
never on a row used by the positive simulation theorem.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Caliper
open Center (Edge)
open ForwardTandem (High blank clear)
open Queue (panel data)
open CTS (Program)

def fill (x : Row) (r : Int) : Row := fun i => if i=r then true else x i

def Contrast (x : Row) (e r l j : Int) :=
  Edge x e ∧ e<r ∧ r< -2 ∧ x r=false ∧
  Edge (fill x r) e ∧ fill x r r=true ∧
  (∀ i, i≠r → fill x r i=x i) ∧
  Scan x l true j ∧ Scan (fill x r) l false l

variable {x : Row} {r l j e k : Int} {b : View} {p : Program} {s n : Nat}

theorem reverse (h : Edge x e) (z : x (-2)=true) (g : High x k) (u : r< -2)
    (a : blank x r=true) (f : Scan x (e+2+r) true j) :
    Contrast x e r (e+2+r) j := by
  have q := (clear ..).mp a
  have p : k<r := by
    by_cases b : r≤k
    · have y := q k b g.1
      rw [g.2.1] at y;contradiction
    omega
  have d : e<r := by
    by_cases b : k<e
    · have y := h.2 k b
      rw [g.2.1] at y;contradiction
    omega
  have same (i : Int) (m : i≠r) : fill x r i=x i := by rw [fill,if_neg m]
  have hit : fill x r r=true := by simp [fill]
  have old : Edge (fill x r) e := by
    refine ⟨(same _ (by omega)).trans h.1,?_⟩
    intro i lo
    rw [same _ (by omega),h.2 _ lo]
  have top : High (fill x r) r := by
    refine ⟨u,hit,?_⟩
    intro i lo hi
    rw [same _ (by omega),q _ (by omega) hi]
  have t := scan ((same (-2) (by omega)).trans z) top old (show e+2+r≤e by omega)
  rw [decide_eq_false (by omega : ¬(e+2+r<e+2+r)),Int.min_self] at t
  exact ⟨h,d,u,q r (Int.le_refl _) u,old,hit,same,f,t⟩

theorem endpoint (p : Program) (u : r< -2)
    (a : Record (data p).length (holding p s r) b n) :
    ∃ v>s, Check (holding p v r) true b := by
  generalize w : holding p s r=y at a
  induction a generalizing s with
  | stop g =>
    subst w
    rw [move] at g
    exact ⟨s+1,by omega,g⟩
  | next g _ ih =>
    subst w
    rw [move] at g
    have k := (g.unique (touch p (Nat.succ_pos s) u)).1.symm
    have v := (g.unique (still p (Nat.succ_pos s) u k)).2
    obtain ⟨i,t,e⟩ := ih v.symm
    exact ⟨i,by omega,e⟩

theorem interior (p : Program) (a : 0<s)
    (g : Record (data p).length (deck p s) b n) :
    ∃ e r l, Contrast b.row e r l b.lower := by
  have u := (high p a).1
  obtain ⟨k,y,f⟩ := endpoint p u g
  have z := (f.unique (touch p (by omega : 0<k) u)).1.symm
  rw [f.1]
  exact ⟨_,_,_,reverse (leftmost p k) (source p k) (high p (by omega)) u z f.2⟩

open Ruler (frame)
open Plan (Target)
open Pulse (Word)
open Siren (target input)

theorem physical {p : Target} {w : Word} {l : Int} {m : Nat}
    (a : Before p w l) (g : Hit p w l m) :
    ∃ t>m, ∃ e r i j, Contrast (frame (input p w) t) e r i j ∧
      run (input p w) t (r+↑t)=false := by
  obtain ⟨t,u,s,v,x,y,z,b,d,k,_,c⟩ := Report.time g
  have h := sound a (Prefix.more b d)
  obtain ⟨_,_,n,_,f⟩ := h
  rw [f] at k
  obtain ⟨e,r,i,mh⟩ := interior (target p).prog
    (Nat.add_pos_left (Queue.range ..).1 _) k
  rw [c] at mh
  exact ⟨s,by omega,e,r,i,z.lower,mh,mh.2.2.2.1⟩

theorem cofinal {p : Target} {w : Word} {l : Int}
    (a : Before p w l) (g : Halts CTS.next p.marked (CTS.initial p.prog w))
    (n : Nat) :
    ∃ m>n, Hit p w l m ∧ ∃ t>m, ∃ e r i j, Contrast (frame (input p w) t) e r i j := by
  obtain ⟨m,u,k⟩ := recurring a g n
  obtain ⟨t,v,e,r,i,j,f,_⟩ := physical a k
  exact ⟨m,by omega,k,t,v,e,r,i,j,f⟩

end Rule30.Rotor.Front.Pair.Compass.Caliper
