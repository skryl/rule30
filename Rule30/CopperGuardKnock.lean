import Rule30.CopperGuardEcho

/-!
Two adjacent fixed cells during one trial. The first high on the
right starts a two-tick test of the left cell. The same rule works
at either parity of the distance to the launching source.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Queue (Panel)
open Copper (lag site)

def FirstRight (x : Row) (c : Int) (t : Nat) :=
  run x t (c+1)=true ∧ ∀ i<t, run x i (c+1)=false

def Knock (x : Row) (c : Int) :=
  ∃ t, FirstRight x c t ∧ run x (t+1) c=true ∧ run x (t+2) c=true

theorem FirstRight.unique {x : Row} {c : Int} {t v : Nat}
    (f : FirstRight x c t) (g : FirstRight x c v) : t=v := by
  by_cases e : t<v
  · have := g.2 t e;rw [f.1] at this;contradiction
  by_cases d : v<t
  · have := f.2 v d;rw [g.1] at this;contradiction
  omega

theorem blankCone {x : Row} {c : Int} {t : Nat}
    (g : ∀ i, c-↑t≤i → i≤c+↑t → x i=false) : run x t c=false := by
  have z (n : Nat) (i : Int) : run (fun _ => false) n i=false := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp [run,step,ih,localRule]
  exact (light_cone (y:=fun _ => false) g).trans (z ..)

variable (q : Panel) (j : Nat) {x : Row}

def opening := q.distance j/2-1

theorem clocked (h : q.clear j x=true) (l : 2≤q.distance j) :
    FirstRight x (site q j) (opening q j) ∧
      ∀ i≤opening q j, run x i (site q j)=false := by
  have e := (q.geometry j).2.1
  obtain ⟨p,z⟩ := (q.blank ..).mp h
  have b : 2*opening q j+1<q.distance j := by unfold opening;omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [show site q j+1=q.source-↑(opening q j) by unfold site opening;omega]
    by_cases a : opening q j=0
    · simp [a,run,p]
    have y := (HeadContact.reaches_iff p).mpr (Copper.corridor q x j h).2
      (2*opening q j) (by omega) (by omega)
    rw [(HeadContact.pair ..).1] at y
    simpa using y
  · intro i a
    apply blankCone
    intro r u v
    exact z _ (by unfold site at u;unfold opening at a;omega)
      (by unfold site at v;unfold opening at a;omega)
  intro i a
  rw [Copper.column q j h i (by unfold lag;omega),decide_eq_false (by omega)]

theorem twoTicks (h : q.clear j x=true) (l : 2≤q.distance j)
    (a : x (q.tap j)=false → x (q.tap j-1)=false) :
    Knock x (site q j) ↔ x (q.tap j)=false := by
  have first := (clocked q j h l).1
  have m := Copper.passage q x j h
  by_cases odd : 2*(q.distance j/2)+1=q.distance j
  · have e : lag q j=opening q j+2 := by unfold lag opening;omega
    rw [e] at m
    constructor
    · rintro ⟨t,k,_,v⟩
      rw [k.unique first,m] at v;simpa using v
    intro g
    refine ⟨_,first,?_,by rw [m,g];rfl⟩
    rw [Copper.column q j h _ (by omega),decide_eq_true (by unfold opening;omega)]
  have e : lag q j=opening q j+1 := by unfold lag opening;omega
  rw [e] at m
  constructor
  · rintro ⟨t,k,v,_⟩
    rw [k.unique first,m] at v;simpa using v
  intro g
  have r : run x (opening q j+1) (site q j)=true := by rw [m,g];rfl
  have z : run x (opening q j+1) (site q j-1)=false := by
    apply blankCone
    intro i u v
    have d := (q.geometry j).2.1
    unfold site at u v
    unfold opening at u v
    by_cases f : i=q.tap j-1
    · rw [f];exact a g
    by_cases f' : i=q.tap j
    · rw [f',g]
    exact ((q.blank ..).mp h).2 _ (by omega) (by omega)
  refine ⟨_,first,r,?_⟩
  rw [run,step,z,r]
  rfl

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
