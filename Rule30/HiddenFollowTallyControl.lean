import Rule30.HiddenFollowTallyLow

/-!
An arbitrary prefix ends at a live register cell. If this one
cell is assigned a trial value, all remaining instructions stay
installed, and their signed contribution is exactly the one
computed from that value.
-/
namespace Rule30.HiddenFollow.Phase.Tally
open HiddenTile
open Ruler (frame)
open Bridge (Arrival)

def remain (u : List Job) := (program u).tail
def Live (x : Row) (j : Int) (d : Bool) (u : List Job) :=
  Tap.Core x j d ∧ Placed x j 531 (remain u)

variable {x y : Row} {j k : Int} {s : State} {p q t : Nat} {v : List Section}
variable {d : Bool} {u : List Job}

theorem Placed.wait (h : Placed x j p v) (e : ∀ i<t, Border (frame x i) j (p+i))
    (l : (p+t)%34=q%34) : Placed (frame x t) j q v := by
  induction v generalizing j p q with
  | nil => trivial
  | cons a v ih =>
    rw [Placed] at h ⊢
    refine ⟨(h.1.wait e).rephase l,ih h.2 ?_ (by omega)⟩
    intro i z
    have r := h.1.wait (t:=i) (fun w b => e w (by omega))
    exact r.west.rephase (by omega)

theorem live (h : Placed x j p (program u)) (r : Arrival x j p s t) :
    Live (frame x (t+mark s)) (j-1194) (Tap.value s) u := by
  have g : program u=.sample::remain u := by cases u <;> rfl
  rw [g,Placed] at h
  have f := (h.1.wait r.1).rephase r.2.2
  have e := Tap.enter r.2.1 f
  have b := Section.pass h.1 r rfl
  rw [←Ruler.add] at e
  refine ⟨e,h.2.wait ?_ ?_⟩
  · intro i l
    have w : mark s≤Section.sample.cost s := by cases s <;> decide
    exact b.1 i (by omega)
  change (p+13+(t+mark s))%34=531%34
  have w : s.phase+mark s=518 := by cases s <;> decide
  have z := r.2.2
  omega

private theorem move (h : Placed x j p v) (e : ∀ i, x i=y (i+k)) :
    Placed y (j+k) p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons a v ih =>
    rw [Placed] at h ⊢
    rw [show j+k-↑a.size=j-↑a.size+k by omega]
    refine ⟨fun i l => ?_,ih h.2⟩
    rw [show j+k-↑a.size+↑i=j-↑a.size+↑i+k by omega,←e]
    exact h.1 i l

theorem Live.physical (h : Live (frame x t) j d u) :
    Live (run x t) (j+↑t) d u := by
  have e : Fir.view (frame x t) j=Fir.view (run x t) (j+↑t) := by
    funext i
    rw [Fir.view,frame,Fir.view,show j+↑t+i=j+i+↑t by omega]
  refine ⟨?_,move h.2 (fun _ => rfl)⟩
  obtain ⟨z,g⟩ := h.1
  rw [e] at g
  exact ⟨z,g⟩

theorem Live.assign (h : Live x j d u) (b : Bool) :
    Live (Relay.put x (j+519) b) j b u := by
  refine ⟨h.1.write b,h.2.congr ?_⟩
  intro i l
  rw [Relay.put,if_neg (by omega)]

def ending (d : Bool) (u : List Job) := contact d u-1909

theorem resume (f : Job) (d : Bool) : width (slot f).tail=11160 ∧ shift (slot f).tail=77 ∧
    legal (Tap.out d) (slot f).tail=true ∧
    Tap.value (finish (Tap.out d) (slot f).tail)=f.op.apply d ∧
    ↑(Tap.delay d+duration (Tap.out d) (slot f).tail+mark (finish (Tap.out d) (slot f).tail))+
      34*f.delta d=(9260:Int) := by
  obtain ⟨g,w⟩ := f
  cases d <;> cases g <;> cases w <;> decide +kernel

theorem Live.end (h : Live x j d u) :
    Arrival x (j-3789-12354*↑u.length) (550+90*u.length) State.low (ending d u) := by
  obtain ⟨z,e⟩ := h.1.exit
  have b : Arrival x j 531 (Tap.out d) (Tap.delay d) := ⟨e,z,by cases d <;> decide⟩
  have r := h.2
  cases u with
  | nil =>
    have w : Placed x j 531 [.panel .one] := r
    rw [Placed] at w
    have g := Section.pass w.1 b (by cases d <;> decide)
    simp only [List.length_nil,Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.add_zero]
    cases d <;> exact g
  | cons f u =>
    have w : Placed x j 531 ((slot f).tail++(assemble u++program [])) := by
      change Placed x j 531 ((slot f++assemble u)++close).tail at r
      rw [List.append_assoc] at r
      exact r
    obtain ⟨q,v,g,k,l⟩ := resume f d
    obtain ⟨a,m⟩ := w.travel b g
    rw [q,v] at a m
    obtain ⟨s,n,t,c,_,y⟩ := execute m a
    have p := terminal c t
    rw [k] at y
    rw [List.length_cons]
    have d1 := (clock d (f::u)).2
    rw [List.length_cons,total] at d1
    rw [show j-3789-12354*↑(u.length+1:Nat)=j-↑(11160:Nat)-12354*↑u.length-4983 by omega,
      show 550+90*(u.length+1)=531+77+90*u.length+32 by omega,
      show ending d (f::u)=n+mark s+3242 by unfold ending;omega]
    exact p

theorem causal (x : Row) (a b c d : Bool) (u v : List Job) :
    let z := init a b c
    let y := Relay.put (run (load x a b c (u++v)) (time z u)) (site z u) d
    Arrival y (ray (u++v).length+↑(time z u)) (550+90*v.length) State.low (ending d v) := by
  obtain ⟨s,t,r,h,_,g⟩ := trace x a b c u v
  have z := (live h r).physical
  rw [g] at z
  have q := (z.assign d).end
  rw [show ((-1737:Int)-12354*↑u.length-1194+↑(time (init a b c) u))+519=
      site (init a b c) u by unfold site;omega,
    show ((-1737:Int)-12354*↑u.length-1194+↑(time (init a b c) u))-3789-12354*↑v.length=
      ray (u++v).length+↑(time (init a b c) u) by unfold ray;rw [List.length_append];omega] at q
  exact q

end Rule30.HiddenFollow.Phase.Tally
