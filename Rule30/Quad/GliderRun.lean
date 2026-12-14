import Rule30.Quad.GliderLine
import Rule30.Cascade

/-!
A gate followed by an unbounded stream of record visits. The proof
uses a suffix of the original program at each arrival. No pulse or
new bit is inserted after the initial row.
-/
namespace Rule30.Quad.Glider
open Packet Ruler

def time (i : Nat) := 210+390*i

def marker (i : Nat) : Int := -523*↑i

def state (x : Row) (i : Nat) := frame x (time i)

variable {x m : Row} {d : Data} {a b : Bool}

theorem orbit (g : Start x m a b) (h : Tape x 0 20 d) (i : Nat) :
    Entry (state x i) (marker i) (a && b) ∧
    Tape (state x i) (marker i) 0 (fun k => d (i+k)) := by
  induction i with
  | zero =>
    obtain ⟨q,r⟩ := g.launch
    have u := (h.follow q).aligned (q:=0) (by decide)
    simpa only [state,time,marker,Nat.mul_zero,Nat.add_zero,Nat.zero_add,
      Int.natCast_zero,Int.mul_zero] using And.intro r u
  | succ i ih =>
    have p := ih.2.process ih.1
    rw [show marker (i+1)=marker i-523 by unfold marker;omega,
      show state x (i+1)=frame (state x i) 390 by
        rw [state,state,←add,show time (i+1)=time i+390 by unfold time;omega]]
    refine ⟨p.2.2,?_⟩
    have w := (p.2.1 390 (Nat.le_refl _)).aligned (q:=0) (by decide)
    rw [show (fun k => d (i+1+k))=(fun k => d (i+(k+1))) by
      funext k;rw [show i+1+k=i+(k+1) by omega]]
    exact w

theorem visits (d : Data) (a b : Bool) (m : Row) (i : Nat) :
    Result (state (line d a b m) i) (marker i-523) (a && b) (d i) ∧
    ∀ s≤390, Tape (frame (line d a b m) (time i+s)) (marker (i+1))
      (24+s) (fun k => d (i+1+k)) := by
  obtain ⟨g,h⟩ := prepared d a b m
  obtain ⟨e,w⟩ := orbit g h i
  have r := w.process e
  refine ⟨r.1,?_⟩
  intro s hs
  rw [add,show marker (i+1)=marker i-523 by unfold marker;omega]
  intro k
  dsimp only
  rw [show i+1+k=i+(k+1) by omega]
  exact r.2.1 s hs k

theorem disabled (g : Start x m a b) (h : Tape x 0 20 d) (off : (a && b)=false)
    (t : Nat) : Tape (frame x t) 0 (20+t) d :=
  h.follow (fun s _ => g.off off s)

theorem signal (d : Data) (a b : Bool) (m : Row) (i : Nat) :
    run (line d a b m) (time i) (211-133*↑i)=(!(a && b)) := by
  obtain ⟨g,h⟩ := prepared d a b m
  have e := (orbit g h i).1
  have atSite : run (line d a b m) (time i) (211-133*↑i)=
      state (line d a b m) i (marker i+↑(1:Nat)) := by
    unfold state frame
    rw [show marker i+↑(1:Nat)+↑(time i)=211-133*↑i by unfold time marker;omega]
  rw [atSite]
  cases c : (a && b) <;> rw [c] at e
  · have w : Clock (state (line d a b m) i) (marker i) 0 := e
    have u := w 0 1 (by decide)
    rw [origin] at u
    exact u.symm.trans (by decide +kernel)
  have w : Has (state (line d a b m) i) (marker i) 4 4 := e
  exact (w 1 (by decide)).symm.trans (by decide)

theorem physical (d : Data) (a b : Bool) (m : Row) (i : Nat) :
    let x := line d a b m
    let q := a && b
    run x (210+390*i) (-46-133*↑i)=d i ∧
    run x (392+390*i) (136-133*↑i)=(d i ^^ q) ∧
    run x (393+390*i) (135-133*↑i)=(d i ^^ q) ∧
    run x (396+390*i) (139-133*↑i)=(q && d i) := by
  have v := (visits d a b m i).1
  have p := v.literal
  have r := v.rewritten
  have c := v.copied
  have w := v.report
  unfold state at p r c w
  rw [←add] at r c w
  unfold frame time marker at p r c w
  rw [show 210+390*i+182=392+390*i by omega] at r
  rw [show 210+390*i+183=393+390*i by omega] at c
  rw [show 210+390*i+186=396+390*i by omega] at w
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [←p];congr 1;omega
  · rw [←r];congr 1;omega
  · rw [←c];congr 1;omega
  · rw [←w];congr 1;omega

theorem exists_report (d : Data) (a b : Bool) (m : Row) :
    (∃ i, run (line d a b m) (396+390*i) (139-133*↑i)=true) ↔
    (a=true ∧ b=true) ∧ ∃ i, d i=true := by
  constructor
  · rintro ⟨i,h⟩
    rw [(physical d a b m i).2.2.2,Bool.and_eq_true,Bool.and_eq_true] at h
    exact ⟨h.1,i,h.2⟩
  rintro ⟨⟨rfl,rfl⟩,i,e⟩
  refine ⟨i,?_⟩
  rw [(physical d true true m i).2.2.2,e];rfl

def interval (i : Nat) := 46*2^(510+523*(i+1))

/-- Every finite part of the passed data is restored. Farther records
are allowed to continue changing on their own schedules. -/
theorem Start.returns (g : Start x m a b) (i s n : Nat) (j : Int) (lo : marker i-523≤j) :
    frame x (s+interval i*n) j=frame x s j := by
  have tail : ∀ k, k<0 → Cascade.frame x 509 (0+46) k=Cascade.frame x 509 0 k := by
    intro k hk
    have eq := g.higher 46 (509-k) (by omega)
    rw [Hidden.reset,←g.bank (509-k) (by omega)] at eq
    simpa only [Cascade.frame,frame,Nat.zero_add,run,Int.natCast_zero,Int.add_zero,
      show (509:Int)+↑(46:Nat)-k=509-k+↑(46:Nat) by omega] using eq
  induction n with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,←ih]
    have v := Cascade.repeat_from_tail x 509 0 46 tail (510+523*(i+1))
      (s+interval i*n) (509-j) (by unfold marker at lo;omega)
    simp only [Cascade.frame,Nat.zero_add] at v
    simpa only [frame,interval,show ∀ r : Nat, (509:Int)+↑r-(509-j)=j+↑r by intro;omega] using v

end Rule30.Quad.Glider
