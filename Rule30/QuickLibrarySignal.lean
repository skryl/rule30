import Rule30.Locality
import Rule30.QuickLibraryRemote
import Rule30.QuickLibraryMarker

/-!
The last k full instructions invert a bit k times while carrying it
towards the station. A light cone to the left of the address cells
repeats one period later, shifted by seven. This excludes an early
report for arbitrarily long programs. The last two instructions use
the dark interval that any early report would create at arrival.
-/
namespace Rule30.Quick.Seven.Library.Carrier
open Decade (Rail Schedule packed rewind)
open FiniteDriver (Machine)

def supply : Nat → Rail
  | 0 => terminal
  | n+1 => (command true).run (supply n)

def Same (r s : Rail) (n : Nat) := ∀ i, i<n → r i=s i

private theorem Same.reversed {r s : Rail} {n : Nat} (h : Same r s n)
    (f : Schedule) (t d : Nat) : Same (rewind r f t d) (rewind s f t d) (n+d) := by
  induction d generalizing t with
  | zero => exact h
  | succ d ih =>
    intro i l
    rw [rewind,rewind]
    exact pull_agree _ _ (fun j _ => ih (t+1) j (by omega))

private theorem Same.more {r s : Rail} {n : Nat} (h : Same r s n) :
    Same ((rest true).run r) ((rest true).run s) (n+85) := by
  have a : Same (insert.run r) (insert.run s) (n+7) := by
    intro i l
    rw [insert,Machine.delay_ok,Machine.delay_ok]
    split
    · rfl
    exact h _ (by omega)
  simp only [rest,Machine.combine,write,second,Wire.of,Mixer.scan]
  exact (a.reversed _ 0 39).reversed _ 0 39

theorem repeat_rail (n : Nat) : Same (supply (n+1)) (supply n) (97*n) := by
  induction n with
  | zero => intro i l;omega
  | succ n ih =>
    have e := ih.more.reversed firstCmd 0 12
    change Same ((command true).run (supply (n+1))) ((command true).run (supply n)) (97*(n+1))
    simp only [command,Machine.combine,first,Wire.of,Mixer.scan,Nat.mul_succ]
    exact e

private theorem carry {z : Row} {n : Nat} {v : Bool} (h : ready z (supply (n+1)) v) :
    ready (here (run z 90) (-7)) (supply n) (!v) := by
  rw [supply] at h
  simpa [nand] using (cycle h).2.2

theorem closer (n t : Nat) (z : Row) :
    run (station (n+1) z) t=station n (here (run z t) (-7)) := by
  rw [station,translated,station,twice]
  rw [show -7*↑(n+1:Nat)= (-7:Int)+ -7*↑n by omega]

theorem landed {z : Row} {v : Bool} {n : Nat} (h : ready z (supply n) v) :
    ready (run (station n z) (90*n)) terminal (flip n v) := by
  induction n generalizing z v with
  | zero =>
    have u : station 0 z=z := by funext i; simp [station,here]
    rw [u, Nat.mul_zero, run, flip]
    exact h
  | succ n ih =>
    rw [show 90*(n+1)=90+90*n by omega, run_add, closer,flip]
    exact ih (carry h)

theorem last {z : Row} {t a : Nat} (l : t<a) (d : a≤180) (h : flash (run z a)) :
    ¬flash (run z t) := by
  intro g
  have e := dark g (a-t) (by omega) (-180) (by omega) (by omega)
  rw [←run_add,show t+(a-t)=a by omega,h _ (by decide) (by decide)] at e
  contradiction

theorem earlier {z : Row} {n t d : Nat} (l : t<90) (u : 7*n+90+t < d)
    (h : ∀ i : Nat, i<d → z (-↑i) = here (run z 90) (-7) (-↑i)) :
    ¬flash (run (station (n+1) z) t) := by
  intro g
  let q : Int := -7*↑n-90
  have e : run z t q = run (here (run z 90) (-7)) t q := by
    apply light_cone
    intro j a b
    let i := (-j).toNat
    rw [show j= -↑i by unfold i;unfold q at a b;omega]
    exact h _ (by unfold i;unfold q at a b;omega)
  have p := dark g 90 (by decide) (-90) (by decide) (by decide)
  have m := g (-83) (by decide) (by decide)
  rw [←run_add,Nat.add_comm t 90,run_add,closer,station,translated,here,
    show -7*↑n+-90=q by unfold q;omega,←e] at p
  rw [station,translated,here,show -7*↑(n+1:Nat)+-83=q by unfold q;omega] at m
  rw [p] at m
  contradiction

theorem noEarly {z : Row} {v : Bool} {n : Nat} (h : ready z (supply n) v)
    {t : Nat} (l : t<90*n) : ¬flash (run (station n z) t) := by
  induction n generalizing z v t with
  | zero => omega
  | succ n ih =>
    by_cases a : t<90
    · by_cases b : n<2
      · exact last l (by omega) (lit (landed h))
      have u := carry h
      apply earlier (d:=97*n) a (by omega)
      intro i p
      obtain ⟨x,_,g⟩ := h
      obtain ⟨y,_,k⟩ := u
      rw [k,g,Decade.west,Decade.west]
      exact repeat_rail n i p
    rw [show t=90+(t-90) by omega,run_add,closer]
    exact ih (carry h) (by omega)

private theorem latch_rail {z : Row} {v : Bool} {n : Nat} (h : ready z (supply (n+1)) v) :
    ∃ x, run z 12 = packed ((rest true).run (supply n)) x := by
  obtain ⟨x,g,rfl⟩ := h
  obtain ⟨_,y,_,e⟩ := Latch.proof v ((rest true).run (supply n)) g
  rw [supply,command,Machine.combine]
  exact ⟨_,e⟩

def raw (n x : Nat) := packed ((rest true).run (supply n)) x

def endTime (n : Nat) := 78+90*n

theorem reached {n x : Nat} {v k : Bool} (h : Fits x (middle v k)) :
    ready (run (station (n+1) (raw n x)) (endTime n)) terminal (flip (n+1) k) := by
  have y : ready (here (run (raw n x) 78) (-7)) (supply n) (!k) := by
    simpa [nand,raw] using (back h true (supply n)).2
  rw [endTime,run_add,closer,flip]
  exact landed y

theorem early {n x : Nat} {v k : Bool} (h : Fits x (middle v k))
    {t : Nat} (l : t<endTime n) : ¬flash (run (station (n+1) (raw n x)) t) := by
  have y : ready (here (run (raw n x) 78) (-7)) (supply n) (!k) := by
    simpa [nand,raw] using (back h true (supply n)).2
  by_cases a : t<78
  · by_cases b : n<2
    · exact last l (by unfold endTime;omega) (lit (reached h))
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨w,g⟩ := latch_rail y
      rw [translated,←run_add] at g
      apply earlier (d:=97*m+85) (by omega) (by omega)
      intro i p
      rw [g,raw,Decade.west,Decade.west]
      exact (repeat_rail m).more i p
  rw [show t=78+(t-78) by omega,run_add,closer]
  exact noEarly y (by unfold endTime at l;omega)

theorem firstHit {n x : Nat} {v k : Bool} (h : Fits x (middle v k)) (b : Bool) (t : Nat) :
    (marker b).fires (run (station (n+1) (raw n x)) t) ↔ t=endTime n ∧ flip (n+1) k=b := by
  by_cases a : t<endTime n
  · exact iff_of_false (fun g => early h a (shines g)) (by omega)
  rw [show t=endTime n+(t-endTime n) by omega,run_add,detection (reached h)]
  exact and_congr_left' (by omega)

end Rule30.Quick.Seven.Library.Carrier
